//! Control-flow graph: successors, predecessors and traversal orders.

use crate::ir::{BlockId, Function};

#[derive(Debug, Clone)]
pub struct Cfg {
    pub succs: Vec<Vec<BlockId>>,
    pub preds: Vec<Vec<BlockId>>,
}

impl Cfg {
    pub fn new(f: &Function) -> Cfg {
        let n = f.blocks.len();
        let mut succs = vec![Vec::new(); n];
        let mut preds = vec![Vec::new(); n];
        for (i, block) in f.blocks.iter().enumerate() {
            for s in block.term.successors() {
                succs[i].push(s);
                preds[s.0].push(BlockId(i));
            }
        }
        Cfg { succs, preds }
    }

    pub fn len(&self) -> usize {
        self.succs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.succs.is_empty()
    }

    /// Blocks reachable from the entry, in reverse postorder.
    ///
    /// In reverse postorder every block comes before its successors, except
    /// along back edges, which is the order forward dataflow problems
    /// converge fastest in.
    pub fn reverse_postorder(&self) -> Vec<BlockId> {
        let n = self.len();
        if n == 0 {
            return Vec::new();
        }
        let mut visited = vec![false; n];
        let mut post = Vec::with_capacity(n);
        let mut stack = vec![(0usize, 0usize)];
        visited[0] = true;
        while let Some(top) = stack.last_mut() {
            let (b, i) = *top;
            if i < self.succs[b].len() {
                top.1 += 1;
                let s = self.succs[b][i].0;
                if !visited[s] {
                    visited[s] = true;
                    stack.push((s, 0));
                }
            } else {
                post.push(BlockId(b));
                stack.pop();
            }
        }
        post.reverse();
        post
    }

    /// `reachable[b]` is true if block `b` can be reached from the entry.
    pub fn reachable(&self) -> Vec<bool> {
        let mut r = vec![false; self.len()];
        for b in self.reverse_postorder() {
            r[b.0] = true;
        }
        r
    }
}

/// Remove blocks that cannot be reached from the entry. Returns true if any
/// block was removed.
pub fn remove_unreachable(f: &mut Function) -> bool {
    let keep = Cfg::new(f).reachable();
    if keep.iter().all(|&k| k) {
        return false;
    }
    f.retain_blocks(&keep);
    true
}

/// Drop phi arguments whose block is no longer a predecessor. Needed after a
/// pass deletes a CFG edge, for example by folding a conditional branch.
pub fn prune_phi_args(f: &mut Function) -> bool {
    let cfg = Cfg::new(f);
    let mut changed = false;
    for (i, block) in f.blocks.iter_mut().enumerate() {
        for inst in &mut block.insts {
            if let crate::ir::Inst::Phi { args, .. } = inst {
                let before = args.len();
                args.retain(|(p, _)| cfg.preds[i].contains(p));
                changed |= args.len() != before;
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;

    #[test]
    fn reverse_postorder_puts_entry_first_and_skips_dead_blocks() {
        let f = parse(
            "fn f(x) {\nentry:\n  cbr x, a, b\na:\n  br c\nb:\n  br c\nc:\n  ret 0\ndead:\n  br c\n}",
        )
        .unwrap();
        let cfg = Cfg::new(&f);
        let rpo = cfg.reverse_postorder();
        assert_eq!(rpo[0], BlockId(0));
        assert_eq!(*rpo.last().unwrap(), BlockId(3));
        assert_eq!(rpo.len(), 4);
        assert_eq!(cfg.reachable(), vec![true, true, true, true, false]);
        assert_eq!(cfg.preds[3], vec![BlockId(1), BlockId(2), BlockId(4)]);
    }

    #[test]
    fn removing_unreachable_blocks_drops_their_phi_args() {
        let mut f = parse(
            "fn f() {\nentry:\n  br j\ndead:\n  br j\nj:\n  y = phi [entry: 1], [dead: 2]\n  ret y\n}",
        )
        .unwrap();
        assert!(remove_unreachable(&mut f));
        assert_eq!(f.blocks.len(), 2);
        assert_eq!(
            f.to_string(),
            "fn f() {\nentry:\n  br j\nj:\n  y = phi [entry: 1]\n  ret y\n}\n"
        );
    }
}
