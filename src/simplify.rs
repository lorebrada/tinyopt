//! Control-flow simplification: merge a block into its predecessor when the
//! predecessor jumps straight to it and it has no other predecessor.
//!
//! Constant propagation leaves many such chains behind once it turns
//! conditional branches into jumps. The merged block's phis have a single
//! argument by construction, so they become plain uses of that argument.

use crate::cfg::{remove_unreachable, Cfg};
use crate::ir::{Function, Inst, Operand, Terminator, Var};
use std::collections::HashMap;

/// Returns true if any block was merged. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let mut changed = remove_unreachable(f);
    loop {
        let cfg = Cfg::new(f);
        let candidate = (0..f.blocks.len()).find_map(|b| match f.blocks[b].term {
            Terminator::Br(s) if s.0 != b && s.0 != 0 && cfg.preds[s.0].len() == 1 => {
                Some((b, s.0))
            }
            _ => None,
        });
        let Some((b, s)) = candidate else {
            return changed;
        };

        let merged = std::mem::take(&mut f.blocks[s].insts);
        let term = std::mem::replace(&mut f.blocks[s].term, Terminator::Ret(Operand::Const(0)));
        let mut single_arg: HashMap<Var, Operand> = HashMap::new();
        for inst in merged {
            match inst {
                Inst::Phi { dst, args } => {
                    single_arg.insert(dst, args[0].1);
                }
                other => f.blocks[b].insts.push(other),
            }
        }
        // Successors of `s` now see `b` as their predecessor.
        for succ in term.successors() {
            for inst in &mut f.blocks[succ.0].insts {
                if let Inst::Phi { args, .. } = inst {
                    for (p, _) in args.iter_mut() {
                        if p.0 == s {
                            p.0 = b;
                        }
                    }
                }
            }
        }
        f.blocks[b].term = term;
        f.replace_uses(&single_arg);
        // `s` is now unreachable.
        remove_unreachable(f);
        changed = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;
    use crate::verify::verify;

    #[test]
    fn merges_a_chain_of_jumps() {
        let src = "fn f(a) {\nentry:\n  x = add a, 1\n  br b1\nb1:\n  y = phi [entry: x]\n  br b2\nb2:\n  z = mul y, 2\n  ret z\n}";
        let mut f = parse(src).unwrap();
        assert!(run(&mut f));
        verify(&f, true).unwrap();
        assert_eq!(
            f.to_string(),
            "fn f(a) {\nentry:\n  x = add a, 1\n  z = mul x, 2\n  ret z\n}\n"
        );
    }

    #[test]
    fn keeps_join_points() {
        let src = "fn f(c) {\nentry:\n  cbr c, l, r\nl:\n  br j\nr:\n  br j\nj:\n  ret 0\n}";
        let mut f = parse(src).unwrap();
        assert!(!run(&mut f));
        assert_eq!(f.blocks.len(), 4);
    }
}
