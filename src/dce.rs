//! Dead code elimination.
//!
//! Mark and sweep over SSA def-use chains: everything a `print` or a
//! terminator needs is live, then everything a live instruction needs, and
//! every pure instruction left unmarked is deleted. Unlike a backward sweep
//! that deletes instructions with no uses, this also removes dead cycles, such
//! as a loop counter that is only used to update itself.

use crate::ir::{Function, Operand};

/// Delete pure instructions whose results are not needed. Returns true if
/// anything was deleted. Requires SSA form.
pub fn run(f: &mut Function) -> bool {
    let nv = f.vars.len();
    let mut def_site: Vec<Option<(usize, usize)>> = vec![None; nv];
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if let Some(d) = inst.dst() {
                def_site[d.0] = Some((b, i));
            }
        }
    }

    fn mark(op: Operand, live: &mut [bool], work: &mut Vec<usize>) {
        if let Operand::Var(v) = op {
            if !live[v.0] {
                live[v.0] = true;
                work.push(v.0);
            }
        }
    }
    let mut live = vec![false; nv];
    let mut work = Vec::new();
    for block in &f.blocks {
        for inst in &block.insts {
            if !inst.is_pure() {
                for op in inst.operands() {
                    mark(op, &mut live, &mut work);
                }
            }
        }
        for op in block.term.operands() {
            mark(op, &mut live, &mut work);
        }
    }
    while let Some(v) = work.pop() {
        if let Some((b, i)) = def_site[v] {
            for op in f.blocks[b].insts[i].operands() {
                mark(op, &mut live, &mut work);
            }
        }
    }

    let mut removed = false;
    for block in &mut f.blocks {
        let before = block.insts.len();
        block
            .insts
            .retain(|inst| !inst.is_pure() || inst.dst().is_some_and(|d| live[d.0]));
        removed |= block.insts.len() != before;
    }
    removed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;
    use crate::ssa::construct;

    #[test]
    fn removes_a_dead_loop_counter_cycle() {
        // `k` only feeds itself; the loop is controlled by `i`.
        let src = "fn f(n) {
entry:
  i = copy 0
  k = copy 0
  br head
head:
  c = lt i, n
  cbr c, body, exit
body:
  k = add k, 7
  i = add i, 1
  br head
exit:
  ret i
}";
        let mut f = construct(&parse(src).unwrap()).unwrap();
        assert!(run(&mut f));
        let text = f.to_string();
        assert!(!text.contains("k."), "{text}");
        assert!(text.contains("i.3 = add i.2, 1"), "{text}");
    }

    #[test]
    fn keeps_prints() {
        let mut f = construct(
            &parse("fn f() {\nentry:\n  x = copy 3\n  print x\n  y = copy 4\n  ret 0\n}").unwrap(),
        )
        .unwrap();
        run(&mut f);
        assert_eq!(
            f.to_string(),
            "fn f() {\nentry:\n  x.1 = copy 3\n  print x.1\n  ret 0\n}\n"
        );
    }
}
