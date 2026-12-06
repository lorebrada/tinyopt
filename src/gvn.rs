//! Dominator-based value numbering.
//!
//! Walk the dominator tree with a scoped hash table from expressions to the
//! variable that first computed them, as in Briggs, Cooper and Simpson,
//! "Value Numbering" (Software: Practice and Experience, 1997). If an
//! expression was already computed in a dominating block, the later
//! computation is replaced by a copy. Operands of commutative operations are
//! put in a canonical order, and `a > b` is rewritten as `b < a`, so that
//! `x + y` and `y + x` get the same number. Phis in the same block with
//! identical arguments are merged too.
//!
//! This catches redundancy along dominating paths only. An expression computed
//! on both arms of an `if` is not merged; that needs partial redundancy
//! elimination.

use crate::cfg::Cfg;
use crate::dom::DomTree;
use crate::ir::{BinOp, BlockId, Function, Inst, Operand, Var};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Expr {
    op: BinOp,
    lhs: Operand,
    rhs: Operand,
}

fn canonical(op: BinOp, lhs: Operand, rhs: Operand) -> Expr {
    let (op, lhs, rhs) = match op {
        BinOp::Gt => (BinOp::Lt, rhs, lhs),
        BinOp::Ge => (BinOp::Le, rhs, lhs),
        _ => (op, lhs, rhs),
    };
    if op.is_commutative() && rhs < lhs {
        Expr {
            op,
            lhs: rhs,
            rhs: lhs,
        }
    } else {
        Expr { op, lhs, rhs }
    }
}

/// Returns true if any instruction was replaced. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let cfg = Cfg::new(f);
    let dt = DomTree::new(&cfg);
    let mut table: HashMap<Expr, Var> = HashMap::new();
    let mut undo: Vec<Expr> = Vec::new();
    let mut changed = false;

    enum Step {
        Enter(BlockId),
        Exit(usize),
    }
    let mut work = vec![Step::Enter(Function::ENTRY)];
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(b) => {
                let mark = undo.len();
                let block = &mut f.blocks[b.0];

                // Phis: merge identical ones, then move the copies after the
                // phi group so that phis stay at the top of the block.
                let n_phis = block.insts.iter().take_while(|i| i.is_phi()).count();
                let mut seen: HashMap<Vec<(BlockId, Operand)>, Var> = HashMap::new();
                let mut phis = Vec::new();
                let mut copies = Vec::new();
                for inst in block.insts.drain(..n_phis) {
                    let Inst::Phi { dst, args } = inst else {
                        unreachable!()
                    };
                    let mut key = args.clone();
                    key.sort();
                    match seen.get(&key) {
                        Some(&prev) => {
                            copies.push(Inst::Copy {
                                dst,
                                src: Operand::Var(prev),
                            });
                            changed = true;
                        }
                        None => {
                            seen.insert(key, dst);
                            phis.push(Inst::Phi { dst, args });
                        }
                    }
                }
                let rest = std::mem::take(&mut block.insts);
                block.insts = phis;
                block.insts.extend(copies);
                block.insts.extend(rest);

                for inst in &mut block.insts {
                    if let Inst::Bin { dst, op, lhs, rhs } = *inst {
                        let e = canonical(op, lhs, rhs);
                        match table.get(&e) {
                            Some(&prev) => {
                                *inst = Inst::Copy {
                                    dst,
                                    src: Operand::Var(prev),
                                };
                                changed = true;
                            }
                            None => {
                                table.insert(e, dst);
                                undo.push(e);
                            }
                        }
                    }
                }
                work.push(Step::Exit(mark));
                for &c in dt.children(b).iter().rev() {
                    work.push(Step::Enter(c));
                }
            }
            Step::Exit(mark) => {
                for e in undo.drain(mark..) {
                    table.remove(&e);
                }
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;
    use crate::ssa::construct;
    use crate::verify::verify;

    #[test]
    fn commutative_and_mirrored_comparisons_match() {
        let src = "fn f(a, b) {\nentry:\n  x = add a, b\n  y = add b, a\n  p = gt a, b\n  q = lt b, a\n  print p\n  print q\n  ret y\n}";
        let mut f = construct(&parse(src).unwrap()).unwrap();
        assert!(run(&mut f));
        verify(&f, true).unwrap();
        let text = f.to_string();
        assert!(text.contains("y.1 = copy x.1"), "{text}");
        assert!(text.contains("q.1 = copy p.1"), "{text}");
    }

    #[test]
    fn only_dominating_computations_are_reused() {
        let src = "fn f(a, c) {\nentry:\n  cbr c, l, r\nl:\n  x = mul a, 2\n  print x\n  br j\nr:\n  y = mul a, 2\n  print y\n  br j\nj:\n  z = mul a, 2\n  ret z\n}";
        let mut f = construct(&parse(src).unwrap()).unwrap();
        assert!(!run(&mut f));
    }

    #[test]
    fn identical_phis_are_merged() {
        let src = "fn f(c) {\nentry:\n  cbr c, l, r\nl:\n  br j\nr:\n  br j\nj:\n  x = phi [l: 1], [r: 2]\n  y = phi [r: 2], [l: 1]\n  z = add x, y\n  ret z\n}";
        let mut f = parse(src).unwrap();
        assert!(run(&mut f));
        verify(&f, true).unwrap();
        assert!(f.to_string().contains("y = copy x"));
    }
}
