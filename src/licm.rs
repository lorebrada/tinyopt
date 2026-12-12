//! Loop-invariant code motion.
//!
//! A natural loop is found from each back edge `t -> h`, where the header `h`
//! dominates `t`: its body is `h` plus every block that reaches `t` without
//! passing through `h`. An instruction in the loop is invariant when every
//! operand is a constant, is defined outside the loop, or is defined by another
//! invariant instruction. Invariant instructions move to the loop's preheader,
//! the one block through which control enters the loop, which is created when
//! the loop does not already have one. Inner loops go first, so an instruction
//! can travel out of several loops in turn.
//!
//! Every operation here is total, so an instruction can be moved even out of a
//! branch that might not run: hoisting never introduces a trap. It can still
//! add work. A hoisted instruction runs once each time control reaches the
//! loop, even if the loop then runs zero times or never reaches the
//! instruction. That is why the pass is not in the default pipeline, whose
//! output must never execute more instructions than its input.

use crate::cfg::Cfg;
use crate::dom::DomTree;
use crate::ir::{Block, BlockId, Function, Inst, Operand, Terminator, Var};
use std::collections::{HashMap, HashSet};

/// A natural loop: its header and the blocks of its body, the header included.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loop {
    pub header: BlockId,
    pub blocks: Vec<BlockId>,
}

/// The natural loops of `f`, innermost first. Back edges to the same header
/// form one loop.
pub fn natural_loops(f: &Function) -> Vec<Loop> {
    let cfg = Cfg::new(f);
    let dom = DomTree::new(&cfg);
    let mut bodies: HashMap<BlockId, HashSet<BlockId>> = HashMap::new();
    for &t in dom.reverse_postorder() {
        for &h in &cfg.succs[t.0] {
            if !dom.dominates(h, t) {
                continue;
            }
            let body = bodies.entry(h).or_insert_with(|| HashSet::from([h]));
            let mut stack = vec![t];
            while let Some(b) = stack.pop() {
                if body.insert(b) {
                    stack.extend(
                        cfg.preds[b.0]
                            .iter()
                            .copied()
                            .filter(|p| dom.is_reachable(*p)),
                    );
                }
            }
        }
    }
    let mut loops: Vec<Loop> = bodies
        .into_iter()
        .map(|(header, body)| {
            let mut blocks: Vec<BlockId> = body.into_iter().collect();
            blocks.sort();
            Loop { header, blocks }
        })
        .collect();
    loops.sort_by_key(|l| (l.blocks.len(), l.header));
    loops
}

/// Returns true if any instruction moved. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let mut changed = false;
    // Each round moves the invariant instructions of one loop, then looks again:
    // a new preheader changes the graph, and what left an inner loop may now be
    // invariant in the loop around it.
    while hoist_one_loop(f) {
        changed = true;
    }
    changed
}

fn hoist_one_loop(f: &mut Function) -> bool {
    let cfg = Cfg::new(f);
    let dom = DomTree::new(&cfg);
    for l in natural_loops(f) {
        let in_loop: HashSet<BlockId> = l.blocks.iter().copied().collect();
        let defined_inside: HashSet<Var> = l
            .blocks
            .iter()
            .flat_map(|b| f.blocks[b.0].insts.iter().filter_map(Inst::dst))
            .collect();
        // Blocks in reverse postorder, so definitions are seen before their uses.
        let order: Vec<BlockId> = dom
            .reverse_postorder()
            .iter()
            .copied()
            .filter(|b| in_loop.contains(b))
            .collect();
        let mut invariant: HashSet<Var> = HashSet::new();
        let mut moves: Vec<(BlockId, usize)> = Vec::new();
        loop {
            let before = moves.len();
            for &b in &order {
                for (i, inst) in f.blocks[b.0].insts.iter().enumerate() {
                    let movable = matches!(inst, Inst::Bin { .. } | Inst::Copy { .. });
                    let dst = match inst.dst() {
                        Some(d) if movable && !invariant.contains(&d) => d,
                        _ => continue,
                    };
                    let operands_ready = inst.operands().into_iter().all(|op| match op {
                        Operand::Const(_) => true,
                        Operand::Var(v) => !defined_inside.contains(&v) || invariant.contains(&v),
                    });
                    if operands_ready {
                        invariant.insert(dst);
                        moves.push((b, i));
                    }
                }
            }
            if moves.len() == before {
                break;
            }
        }
        if moves.is_empty() {
            continue;
        }
        let pre = ensure_preheader(f, &l, &cfg);
        let moved_set: HashSet<(BlockId, usize)> = moves.iter().copied().collect();
        let hoisted: Vec<Inst> = moves
            .iter()
            .map(|&(b, i)| f.blocks[b.0].insts[i].clone())
            .collect();
        for &b in &l.blocks {
            let insts = std::mem::take(&mut f.blocks[b.0].insts);
            f.blocks[b.0].insts = insts
                .into_iter()
                .enumerate()
                .filter(|(i, _)| !moved_set.contains(&(b, *i)))
                .map(|(_, inst)| inst)
                .collect();
        }
        f.blocks[pre.0].insts.extend(hoisted);
        return true;
    }
    false
}

/// The loop's preheader: its only predecessor outside the loop when that block
/// jumps straight to the header, otherwise a new block inserted on the way in.
/// Phi arguments from several outside predecessors are merged by a phi in the
/// new block.
fn ensure_preheader(f: &mut Function, l: &Loop, cfg: &Cfg) -> BlockId {
    let h = l.header;
    let outside: Vec<BlockId> = cfg.preds[h.0]
        .iter()
        .copied()
        .filter(|p| !l.blocks.contains(p))
        .collect();
    if let [p] = outside[..] {
        if f.blocks[p.0].term == Terminator::Br(h) {
            return p;
        }
    }
    let pre = BlockId(f.blocks.len());
    let name = fresh_block_name(f, &format!("{}.pre", f.blocks[h.0].name));
    let mut pre_phis = Vec::new();
    for i in 0..f.blocks[h.0].insts.len() {
        let (dst, args) = match &f.blocks[h.0].insts[i] {
            Inst::Phi { dst, args } => (*dst, args.clone()),
            _ => continue,
        };
        let (from_outside, mut from_inside): (Vec<_>, Vec<_>) =
            args.into_iter().partition(|(p, _)| outside.contains(p));
        let value = match from_outside[..] {
            [(_, v)] => v,
            _ => {
                let base = format!("{}.pre", f.var_name(dst));
                let v = fresh_var(f, &base);
                pre_phis.push(Inst::Phi {
                    dst: v,
                    args: from_outside,
                });
                Operand::Var(v)
            }
        };
        from_inside.push((pre, value));
        if let Inst::Phi { args, .. } = &mut f.blocks[h.0].insts[i] {
            *args = from_inside;
        }
    }
    for &p in &outside {
        for t in f.blocks[p.0].term.targets_mut() {
            if *t == h {
                *t = pre;
            }
        }
    }
    f.blocks.push(Block {
        name,
        insts: pre_phis,
        term: Terminator::Br(h),
    });
    pre
}

fn fresh_block_name(f: &Function, base: &str) -> String {
    let taken: HashSet<&str> = f.blocks.iter().map(|b| b.name.as_str()).collect();
    if !taken.contains(base) {
        return base.to_string();
    }
    (1..)
        .map(|i| format!("{base}{i}"))
        .find(|n| !taken.contains(n.as_str()))
        .unwrap()
}

pub(crate) fn fresh_var(f: &mut Function, base: &str) -> Var {
    let name = if f.vars.iter().any(|v| v == base) {
        (1..)
            .map(|i| format!("{base}{i}"))
            .find(|n| !f.vars.contains(n))
            .unwrap()
    } else {
        base.to_string()
    };
    f.add_var(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::run as interpret;
    use crate::parse::parse;
    use crate::ssa::construct;
    use crate::verify::verify;

    #[test]
    fn finds_nested_loops_innermost_first() {
        let f = parse(
            "fn f(n) {\nentry:\n  br outer\nouter:\n  cbr n, inner, exit\ninner:\n  cbr n, ibody, olatch\n\
             ibody:\n  br inner\nolatch:\n  br outer\nexit:\n  ret 0\n}",
        )
        .unwrap();
        let loops = natural_loops(&f);
        assert_eq!(loops.len(), 2);
        assert_eq!(f.blocks[loops[0].header.0].name, "inner");
        assert_eq!(loops[0].blocks.len(), 2);
        assert_eq!(f.blocks[loops[1].header.0].name, "outer");
        assert_eq!(loops[1].blocks.len(), 4);
    }

    #[test]
    fn hoists_an_invariant_chain_into_the_existing_preheader() {
        let src = "fn f(a, b, n) {\nentry:\n  i = copy 0\n  s = copy 0\n  br head\n\
                   head:\n  c = lt i, n\n  cbr c, body, exit\n\
                   body:\n  x = mul a, b\n  y = add x, 1\n  s = add s, y\n  i = add i, 1\n  br head\n\
                   exit:\n  ret s\n}";
        let ssa = construct(&parse(src).unwrap()).unwrap();
        let mut g = ssa.clone();
        assert!(run(&mut g));
        verify(&g, true).unwrap();
        let entry = &g.blocks[0];
        assert!(entry.insts.iter().any(|i| matches!(
            i,
            Inst::Bin {
                op: crate::ir::BinOp::Mul,
                ..
            }
        )));
        assert!(entry.insts.iter().any(|i| matches!(
            i,
            Inst::Bin {
                op: crate::ir::BinOp::Add,
                lhs: Operand::Var(_),
                rhs: Operand::Const(1),
                ..
            }
        )));
        assert_eq!(
            g.blocks.len(),
            ssa.blocks.len(),
            "the entry block already serves as preheader"
        );
        for args in [[3, 4, 10], [3, 4, 0], [-1, i64::MIN, 5]] {
            let before = interpret(&ssa, &args, 10_000).unwrap();
            let after = interpret(&g, &args, 10_000).unwrap();
            assert_eq!(before.value, after.value);
            if args[2] >= 2 {
                assert!(after.steps < before.steps);
            }
        }
    }

    #[test]
    fn creates_a_preheader_merging_several_entries() {
        let src = "fn f(a, k) {\nentry:\n  cbr k, left, right\nleft:\n  i = copy 1\n  br head\n\
                   right:\n  i = copy 2\n  cbr a, head, exit\n\
                   head:\n  x = mul a, a\n  y = add x, 1\n  i = add i, y\n  c = lt i, 100\n  cbr c, head, exit\n\
                   exit:\n  ret i\n}";
        let ssa = construct(&parse(src).unwrap()).unwrap();
        let mut g = ssa.clone();
        assert!(run(&mut g));
        verify(&g, true).unwrap();
        assert_eq!(g.blocks.len(), ssa.blocks.len() + 1);
        let pre = g.blocks.last().unwrap();
        assert_eq!(pre.name, "head.pre");
        assert!(
            pre.insts.iter().any(Inst::is_phi),
            "the two entries' values meet in the preheader"
        );
        for a in [-3, 0, 1, 5] {
            for k in [0, 1] {
                assert_eq!(
                    interpret(&ssa, &[a, k], 100_000).unwrap().value,
                    interpret(&g, &[a, k], 100_000).unwrap().value
                );
            }
        }
    }

    #[test]
    fn leaves_loop_variant_and_side_effecting_instructions() {
        let src = "fn f(n) {\nentry:\n  i = copy 0\n  br head\nhead:\n  c = lt i, n\n  cbr c, body, exit\n\
                   body:\n  print 7\n  j = add i, 1\n  i = copy j\n  br head\nexit:\n  ret i\n}";
        let mut g = construct(&parse(src).unwrap()).unwrap();
        assert!(!run(&mut g));
    }
}
