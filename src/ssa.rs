//! SSA construction.
//!
//! The classic algorithm of Cytron, Ferrante, Rosen, Wegman and Zadeck,
//! "Efficiently Computing Static Single Assignment Form and the Control
//! Dependence Graph" (TOPLAS 1991), in two steps:
//!
//! 1. Phi placement. A variable assigned in block `x` may need a phi in every
//!    block of the iterated dominance frontier of its assignments. The phis are
//!    pruned with liveness: a phi is only placed where the variable is live on
//!    entry, so no phi is created just to be deleted again ("pruned SSA",
//!    Choi, Cytron and Ferrante, POPL 1991).
//! 2. Renaming. A walk over the dominator tree keeps a stack of current
//!    definitions per variable, gives every assignment a fresh name, and fills
//!    in the phi arguments of each successor.
//!
//! Variables that are read before any assignment read 0 in the source
//! program, so the renamer uses the constant 0 when a stack is empty.

use crate::cfg::{remove_unreachable, Cfg};
use crate::dom::DomTree;
use crate::ir::{BlockId, Function, Inst, Operand, Var};
use std::collections::HashSet;

/// A fixed-size bit set over variables.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VarSet {
    words: Vec<u64>,
}

impl VarSet {
    pub fn new(n: usize) -> VarSet {
        VarSet {
            words: vec![0; n.div_ceil(64)],
        }
    }

    pub fn insert(&mut self, v: Var) {
        self.words[v.0 / 64] |= 1 << (v.0 % 64);
    }

    pub fn remove(&mut self, v: Var) {
        self.words[v.0 / 64] &= !(1 << (v.0 % 64));
    }

    pub fn contains(&self, v: Var) -> bool {
        self.words[v.0 / 64] & (1 << (v.0 % 64)) != 0
    }

    /// `self |= other`; returns true if `self` changed.
    pub fn union_with(&mut self, other: &VarSet) -> bool {
        let mut changed = false;
        for (a, b) in self.words.iter_mut().zip(&other.words) {
            let new = *a | *b;
            changed |= new != *a;
            *a = new;
        }
        changed
    }
}

/// Live-in sets of a function that is not yet in SSA form.
///
/// Backward dataflow: `in(b) = use(b) | (out(b) - def(b))` and
/// `out(b) = union of in(s)` over the successors `s`, iterated to a fixed
/// point in postorder.
pub fn live_in(f: &Function, cfg: &Cfg) -> Vec<VarSet> {
    let n = f.blocks.len();
    let nv = f.vars.len();
    let mut uses = vec![VarSet::new(nv); n];
    let mut defs = vec![VarSet::new(nv); n];
    for (i, block) in f.blocks.iter().enumerate() {
        let read = |op: Operand, uses: &mut VarSet, defs: &VarSet| {
            if let Operand::Var(v) = op {
                if !defs.contains(v) {
                    uses.insert(v);
                }
            }
        };
        for inst in &block.insts {
            for op in inst.operands() {
                read(op, &mut uses[i], &defs[i]);
            }
            if let Some(d) = inst.dst() {
                defs[i].insert(d);
            }
        }
        for op in block.term.operands() {
            read(op, &mut uses[i], &defs[i]);
        }
    }
    let mut live = uses.clone();
    let order: Vec<BlockId> = cfg.reverse_postorder().into_iter().rev().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &order {
            let mut out = VarSet::new(nv);
            for s in &cfg.succs[b.0] {
                out.union_with(&live[s.0]);
            }
            // out - def
            for (o, d) in out.words.iter_mut().zip(&defs[b.0].words) {
                *o &= !*d;
            }
            changed |= live[b.0].union_with(&out);
        }
    }
    live
}

/// Convert a function to SSA form. Unreachable blocks are removed first.
pub fn construct(input: &Function) -> Result<Function, String> {
    if input
        .blocks
        .iter()
        .any(|b| b.insts.iter().any(Inst::is_phi))
    {
        return Err("the input already contains phi instructions".to_string());
    }
    let mut f = input.clone();
    remove_unreachable(&mut f);
    let cfg = Cfg::new(&f);
    let dt = DomTree::new(&cfg);
    let df = dt.frontiers(&cfg);
    let live = live_in(&f, &cfg);
    let nblocks = f.blocks.len();
    let nvars = f.vars.len();

    // Blocks that assign each variable. Parameters are assigned on entry.
    let mut defsites: Vec<Vec<BlockId>> = vec![Vec::new(); nvars];
    for p in &f.params {
        defsites[p.0].push(Function::ENTRY);
    }
    for (i, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(d) = inst.dst() {
                if !defsites[d.0].contains(&BlockId(i)) {
                    defsites[d.0].push(BlockId(i));
                }
            }
        }
    }

    // Phi placement over the iterated dominance frontier, pruned by liveness.
    let mut phi_vars: Vec<Vec<Var>> = vec![Vec::new(); nblocks];
    for (v, sites) in defsites.iter().enumerate() {
        let mut in_frontier = vec![false; nblocks];
        let mut queued = vec![false; nblocks];
        let mut work = sites.clone();
        for b in &work {
            queued[b.0] = true;
        }
        while let Some(x) = work.pop() {
            for &y in &df[x.0] {
                if in_frontier[y.0] {
                    continue;
                }
                in_frontier[y.0] = true;
                if live[y.0].contains(Var(v)) {
                    phi_vars[y.0].push(Var(v));
                }
                if !queued[y.0] {
                    queued[y.0] = true;
                    work.push(y);
                }
            }
        }
    }

    // Renaming.
    let mut out = Function::new(f.name.clone());
    let mut used_names: HashSet<String> = HashSet::new();
    let mut versions = vec![0usize; nvars];
    let mut stacks: Vec<Vec<Operand>> = vec![Vec::new(); nvars];
    for &p in &f.params {
        let name = f.var_name(p).to_string();
        used_names.insert(name.clone());
        let nv = out.add_var(name);
        out.params.push(nv);
        stacks[p.0].push(Operand::Var(nv));
    }
    let mut fresh = |out: &mut Function, v: Var| -> Var {
        loop {
            versions[v.0] += 1;
            let name = format!("{}.{}", f.var_name(v), versions[v.0]);
            if used_names.insert(name.clone()) {
                return out.add_var(name);
            }
        }
    };

    let mut phi_dsts: Vec<Vec<Option<Var>>> =
        phi_vars.iter().map(|vs| vec![None; vs.len()]).collect();
    let mut phi_args: Vec<Vec<Vec<(BlockId, Operand)>>> = phi_vars
        .iter()
        .map(|vs| vec![Vec::new(); vs.len()])
        .collect();
    let mut bodies: Vec<Vec<Inst>> = vec![Vec::new(); nblocks];
    let mut terms: Vec<_> = f.blocks.iter().map(|b| b.term.clone()).collect();

    enum Step {
        Enter(BlockId),
        Exit(Vec<Var>),
    }
    let top = |stacks: &Vec<Vec<Operand>>, v: Var| -> Operand {
        stacks[v.0].last().copied().unwrap_or(Operand::Const(0))
    };
    let mut work = vec![Step::Enter(Function::ENTRY)];
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(b) => {
                let mut pushed = Vec::new();
                for (k, &v) in phi_vars[b.0].iter().enumerate() {
                    let nv = fresh(&mut out, v);
                    phi_dsts[b.0][k] = Some(nv);
                    stacks[v.0].push(Operand::Var(nv));
                    pushed.push(v);
                }
                for inst in &f.blocks[b.0].insts {
                    let mut inst = inst.clone();
                    for op in inst.operands_mut() {
                        if let Operand::Var(v) = *op {
                            *op = top(&stacks, v);
                        }
                    }
                    if let Some(d) = inst.dst() {
                        let nv = fresh(&mut out, d);
                        match &mut inst {
                            Inst::Bin { dst, .. } | Inst::Copy { dst, .. } => *dst = nv,
                            Inst::Phi { .. } | Inst::Print { .. } => unreachable!(),
                        }
                        stacks[d.0].push(Operand::Var(nv));
                        pushed.push(d);
                    }
                    bodies[b.0].push(inst);
                }
                for op in terms[b.0].operands_mut() {
                    if let Operand::Var(v) = *op {
                        *op = top(&stacks, v);
                    }
                }
                for s in &cfg.succs[b.0] {
                    for (k, &v) in phi_vars[s.0].iter().enumerate() {
                        phi_args[s.0][k].push((b, top(&stacks, v)));
                    }
                }
                work.push(Step::Exit(pushed));
                for &c in dt.children(b).iter().rev() {
                    work.push(Step::Enter(c));
                }
            }
            Step::Exit(pushed) => {
                for v in pushed {
                    stacks[v.0].pop();
                }
            }
        }
    }

    for (i, (block, term)) in f.blocks.iter().zip(terms).enumerate() {
        let mut insts = Vec::with_capacity(phi_vars[i].len() + bodies[i].len());
        for (dst, args) in phi_dsts[i].iter().zip(phi_args[i].iter_mut()) {
            let mut args = std::mem::take(args);
            args.sort_by_key(|(p, _)| *p);
            insts.push(Inst::Phi {
                dst: dst.expect("every reachable block is renamed"),
                args,
            });
        }
        insts.append(&mut bodies[i]);
        out.blocks.push(crate::ir::Block {
            name: block.name.clone(),
            insts,
            term,
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;
    use crate::verify::verify;

    const GCD: &str = "fn gcd(a, b) {\nentry:\n  br loop\nloop:\n  done = eq b, 0\n  cbr done, exit, body\nbody:\n  t = rem a, b\n  a = copy b\n  b = copy t\n  br loop\nexit:\n  ret a\n}\n";

    #[test]
    fn gcd_gets_phis_only_at_the_loop_header() {
        let f = parse(GCD).unwrap();
        let ssa = construct(&f).unwrap();
        verify(&ssa, true).unwrap();
        assert_eq!(
            ssa.to_string(),
            "fn gcd(a, b) {
entry:
  br loop
loop:
  a.1 = phi [entry: a], [body: a.2]
  b.1 = phi [entry: b], [body: b.2]
  done.1 = eq b.1, 0
  cbr done.1, exit, body
body:
  t.1 = rem a.1, b.1
  a.2 = copy b.1
  b.2 = copy t.1
  br loop
exit:
  ret a.1
}
"
        );
    }

    #[test]
    fn dead_variables_get_no_phi() {
        // `t` is reassigned in both arms but never read after the join.
        let f = parse(
            "fn f(x) {\nentry:\n  cbr x, a, b\na:\n  t = copy 1\n  print t\n  br j\nb:\n  t = copy 2\n  print t\n  br j\nj:\n  ret x\n}",
        )
        .unwrap();
        let ssa = construct(&f).unwrap();
        verify(&ssa, true).unwrap();
        assert!(ssa.blocks[3].insts.is_empty());
    }

    #[test]
    fn reads_before_assignment_become_zero() {
        let f = parse("fn f() {\nentry:\n  y = add x, 1\n  ret y\n}").unwrap();
        let ssa = construct(&f).unwrap();
        assert_eq!(
            ssa.to_string(),
            "fn f() {\nentry:\n  y.1 = add 0, 1\n  ret y.1\n}\n"
        );
    }

    #[test]
    fn liveness_of_a_loop() {
        let f = parse(GCD).unwrap();
        let cfg = Cfg::new(&f);
        let live = live_in(&f, &cfg);
        let a = Var(0);
        let b = Var(1);
        let t = f.vars.iter().position(|n| n == "t").map(Var).unwrap();
        for (blk, set) in live.iter().enumerate() {
            assert!(set.contains(a), "a live into block {blk}");
        }
        assert!(live[1].contains(b) && live[2].contains(b));
        assert!(!live[3].contains(b));
        assert!(!live[2].contains(t));
    }
}
