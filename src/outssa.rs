//! Out-of-SSA translation: replace phis with copies.
//!
//! A phi `x = phi [p: a], ...` means "on the way from `p`, set `x` to `a`",
//! and all the phis of a block take their values at the same instant. So the
//! translation puts, at the end of each predecessor, a parallel copy that sets
//! every phi's variable at once, and then turns each parallel copy into a
//! sequence of ordinary copies.
//!
//! Two classic mistakes are avoided here (Briggs, Cooper, Harvey and Simpson,
//! "Practical Improvements to the Construction and Destruction of Static Single
//! Assignment Form", 1998):
//!
//! - The lost copy problem. A copy placed at the end of a block that has
//!   another successor also runs on the way to that successor, where it may
//!   overwrite a value still needed. Such critical edges are split first, so
//!   the copies get a block of their own.
//! - The swap problem. Phis such as `a = phi [l: b]` and `b = phi [l: a]` must
//!   exchange two values; copying one after the other would lose one of them.
//!   The parallel copy is sequentialized with the algorithm of Boissinot,
//!   Darte, Rastello, Dupont de Dinechin and Guillon, "Revisiting Out-of-SSA
//!   Translation for Correctness, Code Quality, and Efficiency" (CGO 2009),
//!   which orders the copies so that no value is overwritten before it is read,
//!   and breaks each cycle with one temporary.
//!
//! No coalescing is attempted, so the output keeps every copy.

use crate::cfg::Cfg;
use crate::ir::{Block, BlockId, Function, Inst, Operand, Terminator, Var};
use crate::licm::fresh_var;
use std::collections::{HashMap, HashSet};

/// Statistics of one translation, for tests and the command line.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Stats {
    pub split_edges: usize,
    pub copies: usize,
    /// Copy cycles, each broken with a temporary.
    pub cycles: usize,
}

/// Returns true if anything changed. Requires SSA form; the result has no phis.
pub fn run(f: &mut Function) -> bool {
    let stats = translate(f);
    stats.copies > 0 || stats.split_edges > 0
}

pub fn translate(f: &mut Function) -> Stats {
    let mut stats = Stats::default();
    split_critical_edges(f, &mut stats);
    let cfg = Cfg::new(f);
    for b in 0..f.blocks.len() {
        let phis: Vec<(Var, Vec<(BlockId, Operand)>)> = f.blocks[b]
            .insts
            .iter()
            .filter_map(|i| match i {
                Inst::Phi { dst, args } => Some((*dst, args.clone())),
                _ => None,
            })
            .collect();
        if phis.is_empty() {
            continue;
        }
        f.blocks[b].insts.retain(|i| !i.is_phi());
        for &p in &cfg.preds[b] {
            let parallel: Vec<(Var, Operand)> = phis
                .iter()
                .map(|(dst, args)| {
                    let src = args
                        .iter()
                        .find(|(q, _)| *q == p)
                        .map(|(_, v)| *v)
                        .expect("a phi has an argument for each predecessor");
                    (*dst, src)
                })
                .collect();
            let seq = sequentialize(&parallel, &mut || fresh_var(f, "tmp"), &mut stats);
            f.blocks[p.0].insts.extend(seq);
        }
    }
    stats
}

/// Gives each edge from a block with several successors to a block with phis a
/// block of its own.
fn split_critical_edges(f: &mut Function, stats: &mut Stats) {
    let cfg = Cfg::new(f);
    for b in 0..f.blocks.len() {
        if !f.blocks[b].insts.iter().any(Inst::is_phi) || cfg.preds[b].len() < 2 {
            continue;
        }
        for &p in &cfg.preds[b] {
            if cfg.succs[p.0].len() < 2 {
                continue;
            }
            let e = BlockId(f.blocks.len());
            let name =
                unique_block_name(f, &format!("{}.{}", f.blocks[p.0].name, f.blocks[b].name));
            for t in f.blocks[p.0].term.targets_mut() {
                if t.0 == b {
                    *t = e;
                }
            }
            for inst in &mut f.blocks[b].insts {
                if let Inst::Phi { args, .. } = inst {
                    for (q, _) in args.iter_mut() {
                        if *q == p {
                            *q = e;
                        }
                    }
                }
            }
            f.blocks.push(Block {
                name,
                insts: Vec::new(),
                term: Terminator::Br(BlockId(b)),
            });
            stats.split_edges += 1;
        }
    }
}

fn unique_block_name(f: &Function, base: &str) -> String {
    let taken = |n: &str| f.blocks.iter().any(|b| b.name == n);
    if !taken(base) {
        return base.to_string();
    }
    (1..)
        .map(|i| format!("{base}{i}"))
        .find(|n| !taken(n))
        .unwrap()
}

/// Orders the parallel copy `dst_i = src_i` (all at once) into sequential copies.
///
/// `loc[a]` is where the value `a` had before the parallel copy can be found
/// now, and `pred[b]` is the source `b` must receive. A destination that no
/// remaining copy reads is ready to be written. When only cycles are left,
/// one value is saved in a temporary, which frees its location and unblocks
/// the rest of the cycle. Copies of constants read nothing, so they go last.
///
/// The paper decides whether a destination still needs its copy by testing
/// `b != loc[pred[b]]`. When a value fans out to several destinations that test
/// can fire for one already written, costing a useless temporary and a second
/// copy; tracking the written destinations directly avoids that.
pub fn sequentialize(
    copies: &[(Var, Operand)],
    fresh: &mut dyn FnMut() -> Var,
    stats: &mut Stats,
) -> Vec<Inst> {
    let mut out = Vec::new();
    let mut ready: Vec<Var> = Vec::new();
    let mut todo: Vec<Var> = Vec::new();
    let mut loc: HashMap<Var, Var> = HashMap::new();
    let mut pred: HashMap<Var, Var> = HashMap::new();
    let var_copies: Vec<(Var, Var)> = copies
        .iter()
        .filter_map(|&(d, s)| s.as_var().map(|s| (d, s)))
        .filter(|(d, s)| d != s)
        .collect();
    for &(b, a) in &var_copies {
        loc.insert(a, a);
        pred.insert(b, a);
        todo.push(b);
    }
    for &(b, _) in &var_copies {
        if !loc.contains_key(&b) {
            ready.push(b);
        }
    }
    let emit = |dst: Var, src: Var, out: &mut Vec<Inst>| {
        out.push(Inst::Copy {
            dst,
            src: Operand::Var(src),
        });
    };
    let mut done: HashSet<Var> = HashSet::new();
    while let Some(b) = todo.pop() {
        while let Some(r) = ready.pop() {
            let a = pred[&r];
            let c = loc[&a];
            emit(r, c, &mut out);
            done.insert(r);
            loc.insert(a, r);
            if a == c && pred.contains_key(&a) {
                ready.push(a); // a's value is safe in r, so a can be overwritten
            }
        }
        if !done.contains(&b) {
            // Nothing is ready, so every copy left is part of a cycle, and b still
            // holds a value the cycle needs. Saving it frees b.
            let t = fresh();
            emit(t, b, &mut out);
            loc.insert(b, t);
            ready.push(b);
            todo.push(b);
            stats.cycles += 1;
        }
    }
    for &(d, s) in copies {
        if let Operand::Const(_) = s {
            out.push(Inst::Copy { dst: d, src: s });
        }
    }
    stats.copies += out.len();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gen::Rng;
    use crate::interp::run as interpret;
    use crate::parse::parse;
    use crate::verify::verify;

    /// Runs the copies one after another on `state`.
    fn run_sequential(insts: &[Inst], state: &mut HashMap<Var, i64>) {
        for i in insts {
            if let Inst::Copy { dst, src } = i {
                let v = match src {
                    Operand::Const(c) => *c,
                    Operand::Var(s) => state[s],
                };
                state.insert(*dst, v);
            }
        }
    }

    #[test]
    fn sequential_copies_have_the_parallel_effect() {
        let mut rng = Rng::new(9);
        let mut cycles = 0;
        for _ in 0..5000 {
            let n = 1 + rng.below(6) as usize;
            // Destinations are distinct; sources are any variable or a constant,
            // so there are permutations, fan-outs and chains.
            let mut dsts: Vec<usize> = (0..8).collect();
            for i in (1..dsts.len()).rev() {
                dsts.swap(i, rng.below(i as u64 + 1) as usize);
            }
            let copies: Vec<(Var, Operand)> = dsts[..n]
                .iter()
                .map(|&d| {
                    let src = if rng.chance(15) {
                        Operand::Const(100 + rng.below(10) as i64)
                    } else {
                        Operand::Var(Var(rng.below(8) as usize))
                    };
                    (Var(d), src)
                })
                .collect();
            let mut next_temp = 100;
            let mut stats = Stats::default();
            let seq = sequentialize(
                &copies,
                &mut || {
                    next_temp += 1;
                    Var(next_temp)
                },
                &mut stats,
            );
            cycles += stats.cycles;
            let initial: HashMap<Var, i64> = (0..8).map(|i| (Var(i), i as i64)).collect();
            let mut want = initial.clone();
            for &(d, s) in &copies {
                want.insert(
                    d,
                    match s {
                        Operand::Const(c) => c,
                        Operand::Var(v) => initial[&v],
                    },
                );
            }
            let mut got = initial.clone();
            run_sequential(&seq, &mut got);
            for i in 0..8 {
                assert_eq!(
                    got[&Var(i)],
                    want[&Var(i)],
                    "copies {copies:?} became {seq:?}"
                );
            }
            assert!(seq.len() <= copies.len() + stats.cycles);
        }
        assert!(cycles > 100, "the random copies should contain cycles");
    }

    #[test]
    fn the_swap_problem() {
        // After copy propagation, a loop that swaps two variables each iteration
        // has phis that refer to each other.
        let src = "fn f(n) {\nentry:\n  br head\n\
                   head:\n  a = phi [entry: 1], [head: b]\n  b = phi [entry: 2], [head: a]\n\
                   i = phi [entry: 0], [head: j]\n  j = add i, 1\n  c = lt j, n\n  cbr c, head, exit\n\
                   exit:\n  r = mul a, 10\n  s = add r, b\n  ret s\n}";
        let ssa = parse(src).unwrap();
        verify(&ssa, true).unwrap();
        let mut g = ssa.clone();
        let stats = translate(&mut g);
        verify(&g, false).unwrap();
        assert!(g.blocks.iter().all(|b| !b.insts.iter().any(Inst::is_phi)));
        assert_eq!(stats.cycles, 1);
        assert_eq!(stats.split_edges, 1, "head -> head is critical");
        for n in 0..6 {
            assert_eq!(
                interpret(&ssa, &[n], 1000).unwrap().value,
                interpret(&g, &[n], 1000).unwrap().value
            );
        }
    }

    #[test]
    fn the_lost_copy_problem() {
        // x is the phi's value on entry to each iteration and is still read
        // after the loop: a copy into x at the end of `head` would clobber it on
        // the way out.
        let src = "fn f(n) {\nentry:\n  br head\n\
                   head:\n  x = phi [entry: 1], [head: y]\n  y = add x, 1\n  c = lt y, n\n  cbr c, head, exit\n\
                   exit:\n  ret x\n}";
        let ssa = parse(src).unwrap();
        let mut g = ssa.clone();
        translate(&mut g);
        verify(&g, false).unwrap();
        for n in [0, 1, 2, 5, 9] {
            assert_eq!(
                interpret(&ssa, &[n], 1000).unwrap().value,
                interpret(&g, &[n], 1000).unwrap().value
            );
        }
    }
}
