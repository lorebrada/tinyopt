//! Sparse conditional constant propagation.
//!
//! Wegman and Zadeck, "Constant Propagation with Conditional Branches"
//! (TOPLAS 1991). Constants and reachability are discovered together:
//! a block is only analyzed once an edge into it is known to execute, and a
//! branch on a known constant only marks one of its edges. That finds
//! constants that constant propagation and unreachable-code elimination miss
//! when they run one after the other: a value that is only non-constant along
//! a path that never executes is still a constant.
//!
//! Each variable starts at `Top` (no information yet), can be lowered to one
//! constant, and finally to `Bottom` (not a constant). Values only move down,
//! so the analysis terminates after at most two changes per variable.

use crate::cfg::{prune_phi_args, Cfg};
use crate::ir::{BinOp, Function, Inst, Operand, Terminator, Var};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lattice {
    Top,
    Const(i64),
    Bottom,
}

impl Lattice {
    pub fn meet(self, other: Lattice) -> Lattice {
        match (self, other) {
            (Lattice::Top, x) | (x, Lattice::Top) => x,
            (Lattice::Const(a), Lattice::Const(b)) if a == b => Lattice::Const(a),
            _ => Lattice::Bottom,
        }
    }
}

/// Abstract evaluation of a binary operation.
fn eval(op: BinOp, a: Lattice, b: Lattice) -> Lattice {
    use Lattice::{Bottom, Const, Top};
    if let (Const(x), Const(y)) = (a, b) {
        return Const(op.eval(x, y));
    }
    // x * 0 and x & 0 are 0, and x | -1 is -1, whatever x is.
    match op {
        BinOp::Mul | BinOp::And if a == Const(0) || b == Const(0) => return Const(0),
        BinOp::Or if a == Const(-1) || b == Const(-1) => return Const(-1),
        _ => {}
    }
    if a == Bottom || b == Bottom {
        Bottom
    } else {
        Top
    }
}

#[derive(Clone, Copy)]
enum Site {
    Inst(usize, usize),
    Term(usize),
}

struct Analysis<'a> {
    f: &'a Function,
    value: Vec<Lattice>,
    executable_edges: HashSet<(usize, usize)>,
    visited: Vec<bool>,
    flow_work: Vec<(Option<usize>, usize)>,
    ssa_work: Vec<Var>,
}

impl Analysis<'_> {
    fn operand(&self, op: Operand) -> Lattice {
        match op {
            Operand::Const(c) => Lattice::Const(c),
            Operand::Var(v) => self.value[v.0],
        }
    }

    fn lower(&mut self, v: Var, new: Lattice) {
        let merged = self.value[v.0].meet(new);
        if merged != self.value[v.0] {
            self.value[v.0] = merged;
            self.ssa_work.push(v);
        }
    }

    fn visit_inst(&mut self, b: usize, i: usize) {
        match &self.f.blocks[b].insts[i] {
            Inst::Phi { dst, args } => {
                let mut acc = Lattice::Top;
                for (p, op) in args {
                    if self.executable_edges.contains(&(p.0, b)) {
                        acc = acc.meet(self.operand(*op));
                    }
                }
                self.lower(*dst, acc);
            }
            Inst::Bin { dst, op, lhs, rhs } => {
                let v = eval(*op, self.operand(*lhs), self.operand(*rhs));
                self.lower(*dst, v);
            }
            Inst::Copy { dst, src } => {
                let v = self.operand(*src);
                self.lower(*dst, v);
            }
            Inst::Print { .. } => {}
        }
    }

    fn visit_term(&mut self, b: usize) {
        match &self.f.blocks[b].term {
            Terminator::Br(t) => self.flow_work.push((Some(b), t.0)),
            Terminator::Cbr {
                cond,
                then_bb,
                else_bb,
            } => match self.operand(*cond) {
                Lattice::Const(c) => {
                    let t = if c != 0 { then_bb } else { else_bb };
                    self.flow_work.push((Some(b), t.0));
                }
                Lattice::Bottom => {
                    self.flow_work.push((Some(b), then_bb.0));
                    self.flow_work.push((Some(b), else_bb.0));
                }
                Lattice::Top => {}
            },
            Terminator::Ret(_) => {}
        }
    }
}

/// Run the analysis and return the value of every variable and the set of
/// blocks found reachable.
pub fn analyze(f: &Function) -> (Vec<Lattice>, Vec<bool>, HashSet<(usize, usize)>) {
    let mut uses: Vec<Vec<Site>> = vec![Vec::new(); f.vars.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            for op in inst.operands() {
                if let Operand::Var(v) = op {
                    uses[v.0].push(Site::Inst(b, i));
                }
            }
        }
        for op in block.term.operands() {
            if let Operand::Var(v) = op {
                uses[v.0].push(Site::Term(b));
            }
        }
    }
    let mut a = Analysis {
        f,
        value: vec![Lattice::Top; f.vars.len()],
        executable_edges: HashSet::new(),
        visited: vec![false; f.blocks.len()],
        flow_work: vec![(None, 0)],
        ssa_work: Vec::new(),
    };
    for p in &f.params {
        a.value[p.0] = Lattice::Bottom;
    }
    loop {
        if let Some((from, to)) = a.flow_work.pop() {
            if let Some(p) = from {
                if !a.executable_edges.insert((p, to)) {
                    continue;
                }
            }
            for (i, inst) in f.blocks[to].insts.iter().enumerate() {
                if inst.is_phi() {
                    a.visit_inst(to, i);
                }
            }
            if !a.visited[to] {
                a.visited[to] = true;
                for (i, inst) in f.blocks[to].insts.iter().enumerate() {
                    if !inst.is_phi() {
                        a.visit_inst(to, i);
                    }
                }
                a.visit_term(to);
            }
        } else if let Some(v) = a.ssa_work.pop() {
            for &site in &uses[v.0] {
                match site {
                    Site::Inst(b, i) if a.visited[b] => a.visit_inst(b, i),
                    Site::Term(b) if a.visited[b] => a.visit_term(b),
                    _ => {}
                }
            }
        } else {
            break;
        }
    }
    (a.value, a.visited, a.executable_edges)
}

/// Replace constant variables with their value, turn branches on constants
/// into jumps and delete the blocks that can never run. Returns true if the
/// function changed. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let before = f.clone();
    let (value, visited, edges) = analyze(f);

    // Branches with only one executable edge become unconditional.
    for (b, block) in f.blocks.iter_mut().enumerate() {
        if !visited[b] {
            continue;
        }
        if let Terminator::Cbr {
            then_bb, else_bb, ..
        } = block.term
        {
            let t = edges.contains(&(b, then_bb.0));
            let e = edges.contains(&(b, else_bb.0));
            if t && !e {
                block.term = Terminator::Br(then_bb);
            } else if e && !t {
                block.term = Terminator::Br(else_bb);
            }
        }
    }

    let constants: HashMap<Var, Operand> = value
        .iter()
        .enumerate()
        .filter_map(|(v, l)| match l {
            Lattice::Const(c) => Some((Var(v), Operand::Const(*c))),
            _ => None,
        })
        .collect();
    f.replace_uses(&constants);

    if visited.iter().any(|v| !v) {
        f.retain_blocks(&visited);
    }
    prune_phi_args(f);
    debug_assert!(Cfg::new(f).reachable().iter().all(|&r| r));
    *f != before
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;
    use crate::ssa::construct;
    use crate::verify::verify;

    #[test]
    fn meet_is_a_lattice_meet() {
        use Lattice::*;
        let xs = [Top, Const(1), Const(2), Bottom];
        for a in xs {
            assert_eq!(a.meet(a), a);
            assert_eq!(a.meet(Top), a);
            assert_eq!(a.meet(Bottom), Bottom);
            for b in xs {
                assert_eq!(a.meet(b), b.meet(a));
            }
        }
        assert_eq!(Const(1).meet(Const(2)), Bottom);
    }

    #[test]
    fn finds_a_constant_that_depends_on_an_unreachable_path() {
        // `x` is 2 only inside a branch on a constant false flag, so it is 1
        // everywhere that matters and the whole function returns 42.
        let src = "fn f(n) {
entry:
  x = copy 1
  flag = copy 0
  br head
head:
  c = lt n, 10
  cbr c, body, exit
body:
  cbr flag, never, cont
never:
  x = copy 2
  br cont
cont:
  n = add n, 1
  br head
exit:
  r = add x, 41
  ret r
}";
        let mut f = construct(&parse(src).unwrap()).unwrap();
        assert!(run(&mut f));
        verify(&f, true).unwrap();
        assert!(f.blocks.iter().all(|b| b.name != "never"));
        let exit = f.blocks.iter().find(|b| b.name == "exit").unwrap();
        assert_eq!(exit.term, Terminator::Ret(Operand::Const(42)));
    }

    #[test]
    fn multiplication_by_zero_is_zero_even_for_unknown_values() {
        let src = "fn f(a) {\nentry:\n  x = mul a, 0\n  cbr x, t, e\nt:\n  ret 1\ne:\n  ret 2\n}";
        let mut f = construct(&parse(src).unwrap()).unwrap();
        run(&mut f);
        assert_eq!(f.blocks.len(), 2);
        assert_eq!(f.blocks[1].term, Terminator::Ret(Operand::Const(2)));
    }
}
