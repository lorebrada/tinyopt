//! Copy propagation and trivial phi removal.
//!
//! In SSA form a copy `x = copy y` means `x` and `y` are the same value
//! everywhere `x` is visible, so every use of `x` can read `y` directly. A phi
//! whose arguments are all the same value, ignoring references to itself, is
//! a copy of that value (Braun et al., "Simple and Efficient Construction of
//! Static Single Assignment Form", CC 2013, call these trivial phis). The
//! copies are left in place for dead code elimination to delete.

use crate::ir::{Function, Inst, Operand, Var};
use std::collections::HashMap;

/// Returns true if any use was rewritten. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let mut map: HashMap<Var, Operand> = HashMap::new();
    for block in &f.blocks {
        for inst in &block.insts {
            match inst {
                Inst::Copy { dst, src } if *src != Operand::Var(*dst) => {
                    map.insert(*dst, *src);
                }
                Inst::Phi { dst, args } => {
                    if let Some(same) = trivial_phi_value(*dst, args.iter().map(|(_, op)| *op)) {
                        map.insert(*dst, same);
                    }
                }
                _ => {}
            }
        }
    }
    f.replace_uses(&map)
}

/// If every argument other than `dst` itself is the same operand, return it.
fn trivial_phi_value(dst: Var, args: impl Iterator<Item = Operand>) -> Option<Operand> {
    let mut unique = None;
    for op in args {
        if op == Operand::Var(dst) {
            continue;
        }
        match unique {
            None => unique = Some(op),
            Some(u) if u == op => {}
            Some(_) => return None,
        }
    }
    unique
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;

    #[test]
    fn follows_copy_chains() {
        let mut f =
            parse("fn f(a) {\nentry:\n  b = copy a\n  c = copy b\n  d = add c, c\n  ret d\n}")
                .unwrap();
        assert!(run(&mut f));
        assert!(f.to_string().contains("d = add a, a"));
    }

    #[test]
    fn removes_phis_that_only_see_one_value() {
        let src = "fn f(a) {\nentry:\n  br head\nhead:\n  x = phi [entry: a], [body: x]\n  c = lt x, 3\n  cbr c, body, exit\nbody:\n  br head\nexit:\n  ret x\n}";
        let mut f = parse(src).unwrap();
        assert!(run(&mut f));
        assert!(f.to_string().contains("c = lt a, 3"));
        assert!(f.to_string().contains("ret a"));
    }
}
