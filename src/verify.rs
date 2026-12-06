//! Structural checks, run after parsing and after every pass in the tests.

use crate::cfg::Cfg;
use crate::dom::DomTree;
use crate::ir::{BlockId, Function, Inst, Operand};
use std::collections::HashSet;

/// Check that `f` is well formed. With `ssa == true`, also check the SSA
/// properties: every variable has exactly one definition, and every use is
/// dominated by that definition (for phi arguments: the definition dominates
/// the end of the corresponding predecessor).
pub fn verify(f: &Function, ssa: bool) -> Result<(), String> {
    let n = f.blocks.len();
    let nv = f.vars.len();
    if n == 0 {
        return Err("the function has no blocks".into());
    }
    let mut names = HashSet::new();
    for b in &f.blocks {
        if !names.insert(&b.name) {
            return Err(format!("duplicate block name `{}`", b.name));
        }
    }
    let mut vnames = HashSet::new();
    for v in &f.vars {
        if !vnames.insert(v) {
            return Err(format!("duplicate variable name `{v}`"));
        }
    }
    let var_ok = |op: Operand| match op {
        Operand::Var(v) => v.0 < nv,
        Operand::Const(_) => true,
    };
    for b in &f.blocks {
        for t in b.term.successors() {
            if t.0 >= n {
                return Err(format!("block `{}` branches to a missing block", b.name));
            }
        }
        for inst in &b.insts {
            if !inst.operands().into_iter().all(var_ok) || inst.dst().is_some_and(|d| d.0 >= nv) {
                return Err(format!("block `{}` uses an unknown variable", b.name));
            }
            if let Inst::Phi { args, .. } = inst {
                if args.iter().any(|(p, _)| p.0 >= n) {
                    return Err(format!("a phi in `{}` names a missing block", b.name));
                }
            }
        }
        if !b.term.operands().into_iter().all(var_ok) {
            return Err(format!("block `{}` uses an unknown variable", b.name));
        }
    }

    let cfg = Cfg::new(f);
    if !cfg.preds[0].is_empty() {
        return Err(format!(
            "the entry block `{}` has predecessors",
            f.blocks[0].name
        ));
    }

    for (i, b) in f.blocks.iter().enumerate() {
        let mut past_phis = false;
        for inst in &b.insts {
            match inst {
                Inst::Phi { dst, args } => {
                    if past_phis {
                        return Err(format!(
                            "phi `{}` is not at the start of `{}`",
                            f.var_name(*dst),
                            b.name
                        ));
                    }
                    let mut got: Vec<BlockId> = args.iter().map(|(p, _)| *p).collect();
                    got.sort();
                    let mut want = cfg.preds[i].clone();
                    want.sort();
                    if got != want {
                        return Err(format!(
                            "phi `{}` in `{}` needs one argument per predecessor",
                            f.var_name(*dst),
                            b.name
                        ));
                    }
                }
                _ => past_phis = true,
            }
        }
    }

    let mut params = HashSet::new();
    for p in &f.params {
        if !params.insert(*p) {
            return Err(format!("parameter `{}` appears twice", f.var_name(*p)));
        }
    }

    if !ssa {
        return Ok(());
    }

    // def[v] = (block, position). Parameters sit before the first instruction.
    let mut def: Vec<Option<(usize, isize)>> = vec![None; nv];
    for p in &f.params {
        def[p.0] = Some((0, -1));
    }
    for (bi, b) in f.blocks.iter().enumerate() {
        for (ii, inst) in b.insts.iter().enumerate() {
            if let Some(d) = inst.dst() {
                if def[d.0].is_some() {
                    return Err(format!("`{}` is defined more than once", f.var_name(d)));
                }
                def[d.0] = Some((bi, ii as isize));
            }
        }
    }

    let dt = DomTree::new(&cfg);
    let check_use = |v: crate::ir::Var, block: usize, pos: isize| -> Result<(), String> {
        let Some((db, dp)) = def[v.0] else {
            return Err(format!("`{}` is used but never defined", f.var_name(v)));
        };
        let ok = if db == block {
            dp < pos
        } else {
            dt.dominates(BlockId(db), BlockId(block))
        };
        if ok {
            Ok(())
        } else {
            Err(format!(
                "the definition of `{}` does not dominate its use in `{}`",
                f.var_name(v),
                f.blocks[block].name
            ))
        }
    };
    for (bi, b) in f.blocks.iter().enumerate() {
        if !dt.is_reachable(BlockId(bi)) {
            continue;
        }
        for (ii, inst) in b.insts.iter().enumerate() {
            match inst {
                Inst::Phi { args, .. } => {
                    for (p, op) in args {
                        if let Operand::Var(v) = op {
                            if dt.is_reachable(*p) {
                                // Available at the end of the predecessor.
                                check_use(*v, p.0, isize::MAX)?;
                            }
                        }
                    }
                }
                _ => {
                    for op in inst.operands() {
                        if let Operand::Var(v) = op {
                            check_use(v, bi, ii as isize)?;
                        }
                    }
                }
            }
        }
        for op in b.term.operands() {
            if let Operand::Var(v) = op {
                check_use(v, bi, isize::MAX)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;

    #[test]
    fn rejects_double_definitions_in_ssa_mode() {
        let f = parse("fn f() {\nentry:\n  x = copy 1\n  x = copy 2\n  ret x\n}").unwrap();
        assert!(verify(&f, false).is_ok());
        assert!(verify(&f, true).unwrap_err().contains("more than once"));
    }

    #[test]
    fn rejects_uses_that_are_not_dominated() {
        let f = parse(
            "fn f(c) {\nentry:\n  cbr c, a, b\na:\n  x = copy 1\n  br j\nb:\n  br j\nj:\n  ret x\n}",
        )
        .unwrap();
        assert!(verify(&f, true).unwrap_err().contains("dominate"));
    }

    #[test]
    fn rejects_phis_with_missing_arguments() {
        let f = parse(
            "fn f(c) {\nentry:\n  cbr c, a, b\na:\n  br j\nb:\n  br j\nj:\n  x = phi [a: 1]\n  ret x\n}",
        )
        .unwrap();
        assert!(verify(&f, false)
            .unwrap_err()
            .contains("one argument per predecessor"));
    }
}
