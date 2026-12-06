//! Algebraic simplification of single instructions.
//!
//! Folds operations on two constants and applies identities such as `x + 0`,
//! `x * 1`, `x - x` and `x == x`. Every rule holds for all 64-bit inputs under
//! the IR's total arithmetic; the tests check each one exhaustively on a set
//! of edge-case values. Note what is missing: `x / x` is not 1, because
//! `0 / 0` is -1.

use crate::ir::{BinOp, Function, Inst, Operand};

/// Simplify `lhs op rhs` to a single operand, if an identity applies.
pub fn simplify(op: BinOp, lhs: Operand, rhs: Operand) -> Option<Operand> {
    use Operand::Const as C;
    if let (C(a), C(b)) = (lhs, rhs) {
        return Some(C(op.eval(a, b)));
    }
    let same = lhs == rhs;
    let shift_by_zero = matches!(rhs, C(k) if k & 63 == 0);
    match op {
        BinOp::Add if rhs == C(0) => Some(lhs),
        BinOp::Add if lhs == C(0) => Some(rhs),
        BinOp::Sub if rhs == C(0) => Some(lhs),
        BinOp::Sub if same => Some(C(0)),
        BinOp::Mul if rhs == C(1) => Some(lhs),
        BinOp::Mul if lhs == C(1) => Some(rhs),
        BinOp::Mul if lhs == C(0) || rhs == C(0) => Some(C(0)),
        BinOp::Div if rhs == C(1) => Some(lhs),
        BinOp::Rem if rhs == C(1) || rhs == C(-1) => Some(C(0)),
        BinOp::And if lhs == C(0) || rhs == C(0) => Some(C(0)),
        BinOp::And if rhs == C(-1) => Some(lhs),
        BinOp::And if lhs == C(-1) => Some(rhs),
        BinOp::And if same => Some(lhs),
        BinOp::Or if rhs == C(0) => Some(lhs),
        BinOp::Or if lhs == C(0) => Some(rhs),
        BinOp::Or if lhs == C(-1) || rhs == C(-1) => Some(C(-1)),
        BinOp::Or if same => Some(lhs),
        BinOp::Xor if rhs == C(0) => Some(lhs),
        BinOp::Xor if lhs == C(0) => Some(rhs),
        BinOp::Xor if same => Some(C(0)),
        BinOp::Shl | BinOp::Shr if shift_by_zero => Some(lhs),
        BinOp::Shl | BinOp::Shr if lhs == C(0) => Some(C(0)),
        BinOp::Eq | BinOp::Le | BinOp::Ge if same => Some(C(1)),
        BinOp::Ne | BinOp::Lt | BinOp::Gt if same => Some(C(0)),
        _ => None,
    }
}

/// Rewrite every simplifiable binary operation as a copy. Returns true if
/// anything changed. Works before and after SSA construction.
pub fn run(f: &mut Function) -> bool {
    let mut changed = false;
    for block in &mut f.blocks {
        for inst in &mut block.insts {
            if let Inst::Bin { dst, op, lhs, rhs } = *inst {
                if let Some(src) = simplify(op, lhs, rhs) {
                    *inst = Inst::Copy { dst, src };
                    changed = true;
                }
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Var;

    const SAMPLES: [i64; 12] = [
        i64::MIN,
        i64::MIN + 1,
        -64,
        -2,
        -1,
        0,
        1,
        2,
        63,
        64,
        1 << 40,
        i64::MAX,
    ];

    /// Every rule must agree with evaluation, for every operand that the rule
    /// can match: `x` is a variable that takes each sample value in turn.
    #[test]
    fn every_identity_holds_for_edge_case_values() {
        let x = Operand::Var(Var(0));
        let consts: Vec<Operand> = SAMPLES.iter().map(|&c| Operand::Const(c)).collect();
        let shapes: Vec<(Operand, Operand)> = std::iter::once((x, x))
            .chain(consts.iter().flat_map(|&c| [(x, c), (c, x)]))
            .collect();
        for op in BinOp::ALL {
            for &(l, r) in &shapes {
                let Some(result) = simplify(op, l, r) else {
                    continue;
                };
                for &v in &SAMPLES {
                    let get = |o: Operand| match o {
                        Operand::Const(c) => c,
                        Operand::Var(_) => v,
                    };
                    assert_eq!(
                        get(result),
                        op.eval(get(l), get(r)),
                        "{op:?} {l:?} {r:?} with x = {v}"
                    );
                }
            }
        }
    }

    #[test]
    fn x_div_x_is_left_alone() {
        let x = Operand::Var(Var(0));
        assert_eq!(simplify(BinOp::Div, x, x), None);
    }
}
