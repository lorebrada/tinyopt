//! Dominator trees and dominance frontiers.
//!
//! Block `a` dominates block `b` if every path from the entry to `b` passes
//! through `a`. The immediate dominators are computed with the iterative
//! algorithm of Cooper, Harvey and Kennedy, "A Simple, Fast Dominance
//! Algorithm" (2001): it is a few lines long and in practice as fast as
//! Lengauer-Tarjan on the graphs compilers see. The dominance frontiers use the
//! same paper's method, which walks up the tree from each predecessor of a
//! join point.

use crate::cfg::Cfg;
use crate::ir::BlockId;

#[derive(Debug, Clone)]
pub struct DomTree {
    idom: Vec<Option<BlockId>>,
    children: Vec<Vec<BlockId>>,
    rpo: Vec<BlockId>,
    reachable: Vec<bool>,
}

impl DomTree {
    pub fn new(cfg: &Cfg) -> DomTree {
        let n = cfg.len();
        let rpo = cfg.reverse_postorder();
        let mut order = vec![usize::MAX; n];
        for (i, b) in rpo.iter().enumerate() {
            order[b.0] = i;
        }
        // doms[b] = immediate dominator of b; the entry points to itself.
        let mut doms: Vec<Option<usize>> = vec![None; n];
        if n > 0 {
            doms[0] = Some(0);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let mut new_idom: Option<usize> = None;
                for &p in &cfg.preds[b.0] {
                    if doms[p.0].is_none() {
                        continue; // not processed yet, or unreachable
                    }
                    new_idom = Some(match new_idom {
                        None => p.0,
                        Some(cur) => intersect(&doms, &order, p.0, cur),
                    });
                }
                if new_idom.is_some() && doms[b.0] != new_idom {
                    doms[b.0] = new_idom;
                    changed = true;
                }
            }
        }
        let mut idom = vec![None; n];
        let mut children = vec![Vec::new(); n];
        let mut reachable = vec![false; n];
        for &b in &rpo {
            reachable[b.0] = true;
        }
        for &b in rpo.iter().skip(1) {
            let d = doms[b.0].expect("every reachable block has an immediate dominator");
            idom[b.0] = Some(BlockId(d));
            children[d].push(b);
        }
        DomTree {
            idom,
            children,
            rpo,
            reachable,
        }
    }

    /// The immediate dominator, or `None` for the entry and unreachable blocks.
    pub fn idom(&self, b: BlockId) -> Option<BlockId> {
        self.idom[b.0]
    }

    /// Children in the dominator tree, in reverse postorder.
    pub fn children(&self, b: BlockId) -> &[BlockId] {
        &self.children[b.0]
    }

    pub fn reverse_postorder(&self) -> &[BlockId] {
        &self.rpo
    }

    pub fn is_reachable(&self, b: BlockId) -> bool {
        self.reachable[b.0]
    }

    /// Does `a` dominate `b`? Every block dominates itself.
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        if !self.reachable[b.0] {
            return false;
        }
        let mut x = b;
        loop {
            if x == a {
                return true;
            }
            match self.idom[x.0] {
                Some(p) => x = p,
                None => return false,
            }
        }
    }

    /// Dominance frontier of every block: `DF(x)` is the set of blocks `y`
    /// such that `x` dominates a predecessor of `y` but does not strictly
    /// dominate `y`. This is where SSA construction places phi functions.
    pub fn frontiers(&self, cfg: &Cfg) -> Vec<Vec<BlockId>> {
        let mut df: Vec<Vec<BlockId>> = vec![Vec::new(); cfg.len()];
        for &b in &self.rpo {
            let preds: Vec<BlockId> = cfg.preds[b.0]
                .iter()
                .copied()
                .filter(|p| self.reachable[p.0])
                .collect();
            if preds.len() < 2 {
                continue;
            }
            let stop = self.idom[b.0];
            for p in preds {
                let mut runner = Some(p);
                while runner != stop {
                    let r = runner.expect("the walk stops at idom(b), which dominates p");
                    if !df[r.0].contains(&b) {
                        df[r.0].push(b);
                    }
                    runner = self.idom[r.0];
                }
            }
        }
        df
    }
}

fn intersect(doms: &[Option<usize>], order: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while order[a] > order[b] {
            a = doms[a].expect("processed");
        }
        while order[b] > order[a] {
            b = doms[b].expect("processed");
        }
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::Cfg;
    use crate::parse::parse;

    fn ids(v: &[usize]) -> Vec<BlockId> {
        v.iter().map(|&i| BlockId(i)).collect()
    }

    #[test]
    fn diamond() {
        // entry -> a, b -> join
        let f = parse(
            "fn f(x) {\nentry:\n  cbr x, a, b\na:\n  br join\nb:\n  br join\njoin:\n  ret 0\n}",
        )
        .unwrap();
        let cfg = Cfg::new(&f);
        let dt = DomTree::new(&cfg);
        assert_eq!(dt.idom(BlockId(0)), None);
        assert_eq!(dt.idom(BlockId(1)), Some(BlockId(0)));
        assert_eq!(dt.idom(BlockId(2)), Some(BlockId(0)));
        assert_eq!(dt.idom(BlockId(3)), Some(BlockId(0)));
        assert!(dt.dominates(BlockId(0), BlockId(3)));
        assert!(!dt.dominates(BlockId(1), BlockId(3)));
        let df = dt.frontiers(&cfg);
        assert_eq!(df[1], ids(&[3]));
        assert_eq!(df[2], ids(&[3]));
        assert!(df[0].is_empty());
        assert!(df[3].is_empty());
    }

    #[test]
    fn loop_header_is_in_its_own_frontier() {
        // entry -> head <-> body, head -> exit
        let f = parse(
            "fn f(x) {\nentry:\n  br head\nhead:\n  cbr x, body, exit\nbody:\n  br head\nexit:\n  ret 0\n}",
        )
        .unwrap();
        let cfg = Cfg::new(&f);
        let dt = DomTree::new(&cfg);
        assert_eq!(dt.idom(BlockId(2)), Some(BlockId(1)));
        assert_eq!(dt.idom(BlockId(3)), Some(BlockId(1)));
        let df = dt.frontiers(&cfg);
        assert_eq!(df[1], ids(&[1]));
        assert_eq!(df[2], ids(&[1]));
        assert!(df[3].is_empty());
    }

    #[test]
    fn irreducible_graph() {
        // entry branches into the middle of a two-block cycle.
        let f = parse(
            "fn f(x) {\nentry:\n  cbr x, a, b\na:\n  cbr x, b, exit\nb:\n  cbr x, a, exit\nexit:\n  ret 0\n}",
        )
        .unwrap();
        let cfg = Cfg::new(&f);
        let dt = DomTree::new(&cfg);
        for b in 1..4 {
            assert_eq!(dt.idom(BlockId(b)), Some(BlockId(0)), "block {b}");
        }
        let df = dt.frontiers(&cfg);
        assert_eq!(df[1].len(), 2);
        assert!(df[1].contains(&BlockId(2)) && df[1].contains(&BlockId(3)));
        assert!(df[2].contains(&BlockId(1)) && df[2].contains(&BlockId(3)));
    }

    /// Check the iterative algorithm against the definition: `a` dominates `b`
    /// iff `b` is unreachable once `a` is deleted from the graph.
    #[test]
    fn agrees_with_the_definition_on_random_graphs() {
        let mut rng = crate::gen::Rng::new(7);
        for _ in 0..200 {
            let n = 2 + rng.below(9) as usize;
            // Random edges; nothing branches back to the entry block.
            let mut succs = vec![Vec::new(); n];
            for s in succs.iter_mut() {
                let k = rng.below(3);
                for _ in 0..k {
                    let t = 1 + rng.below(n as u64 - 1) as usize;
                    if !s.contains(&BlockId(t)) {
                        s.push(BlockId(t));
                    }
                }
            }
            let mut preds = vec![Vec::new(); n];
            for (b, s) in succs.iter().enumerate() {
                for t in s {
                    preds[t.0].push(BlockId(b));
                }
            }
            let cfg = Cfg { succs, preds };
            let dt = DomTree::new(&cfg);
            let reach = cfg.reachable();
            for (a, &reach_a) in reach.iter().enumerate() {
                let without_a = reachable_without(&cfg, a);
                for (b, (&reach_b, &still_reachable)) in reach.iter().zip(&without_a).enumerate() {
                    if !reach_b {
                        assert!(!dt.dominates(BlockId(a), BlockId(b)));
                        continue;
                    }
                    let expected = a == b || (reach_a && !still_reachable);
                    assert_eq!(
                        dt.dominates(BlockId(a), BlockId(b)),
                        expected,
                        "a={a} b={b} succs={:?}",
                        cfg.succs
                    );
                }
            }
        }
    }

    fn reachable_without(cfg: &Cfg, removed: usize) -> Vec<bool> {
        let mut seen = vec![false; cfg.len()];
        if removed == 0 {
            return seen;
        }
        let mut stack = vec![0];
        seen[0] = true;
        while let Some(b) = stack.pop() {
            for s in &cfg.succs[b] {
                if s.0 != removed && !seen[s.0] {
                    seen[s.0] = true;
                    stack.push(s.0);
                }
            }
        }
        seen
    }
}
