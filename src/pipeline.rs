//! Passes by name, and the default optimization pipeline.

use crate::ir::Function;
use crate::verify::verify;
use crate::{copyprop, dce, gvn, licm, outssa, peephole, sccp, simplify, ssa};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    /// Convert to SSA form (must come first).
    Ssa,
    /// Constant folding and algebraic identities.
    Peephole,
    /// Sparse conditional constant propagation.
    Sccp,
    /// Copy propagation and trivial phi removal.
    CopyProp,
    /// Dominator-based global value numbering.
    Gvn,
    /// Dead code elimination.
    Dce,
    /// Merge straight-line blocks.
    Simplify,
    /// Loop-invariant code motion (not in the default pipeline: see `licm`).
    Licm,
    /// Replace phis with copies; the result is no longer in SSA form.
    OutOfSsa,
}

impl Pass {
    pub const ALL: [Pass; 9] = [
        Pass::Ssa,
        Pass::Peephole,
        Pass::Sccp,
        Pass::CopyProp,
        Pass::Gvn,
        Pass::Dce,
        Pass::Simplify,
        Pass::Licm,
        Pass::OutOfSsa,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Pass::Ssa => "ssa",
            Pass::Peephole => "peephole",
            Pass::Sccp => "sccp",
            Pass::CopyProp => "copyprop",
            Pass::Gvn => "gvn",
            Pass::Dce => "dce",
            Pass::Simplify => "simplify",
            Pass::Licm => "licm",
            Pass::OutOfSsa => "outssa",
        }
    }

    pub fn from_name(s: &str) -> Option<Pass> {
        Pass::ALL.iter().copied().find(|p| p.name() == s)
    }

    /// Run the pass in place. Returns whether the function changed.
    pub fn run(self, f: &mut Function) -> Result<bool, String> {
        if self == Pass::Ssa {
            *f = ssa::construct(f)?;
            return Ok(true);
        }
        if self != Pass::Peephole {
            verify(f, true)
                .map_err(|e| format!("`{}` needs SSA form ({e}); run `ssa` first", self.name()))?;
        }
        Ok(match self {
            Pass::Ssa => unreachable!(),
            Pass::Peephole => peephole::run(f),
            Pass::Sccp => sccp::run(f),
            Pass::CopyProp => copyprop::run(f),
            Pass::Gvn => gvn::run(f),
            Pass::Dce => dce::run(f),
            Pass::Simplify => simplify::run(f),
            Pass::Licm => licm::run(f),
            Pass::OutOfSsa => outssa::run(f),
        })
    }
}

/// The passes `optimize` repeats until nothing changes.
pub const ROUND: [Pass; 7] = [
    Pass::Peephole,
    Pass::Sccp,
    Pass::CopyProp,
    Pass::Gvn,
    Pass::CopyProp,
    Pass::Dce,
    Pass::Simplify,
];

/// Convert to SSA and run [`ROUND`] to a fixed point (at most 10 rounds).
pub fn optimize(f: &Function) -> Result<Function, String> {
    let mut g = ssa::construct(f)?;
    to_fixed_point(&mut g, &ROUND)?;
    Ok(g)
}

/// [`optimize`], then loop-invariant code motion, then the round again to clean
/// up after it. Unlike `optimize`, the result can execute more instructions than
/// the input when a loop runs zero times (see [`licm`]).
pub fn optimize_loops(f: &Function) -> Result<Function, String> {
    let mut g = optimize(f)?;
    if Pass::Licm.run(&mut g)? {
        to_fixed_point(&mut g, &ROUND)?;
    }
    Ok(g)
}

fn to_fixed_point(g: &mut Function, passes: &[Pass]) -> Result<(), String> {
    for _ in 0..10 {
        let mut changed = false;
        for pass in passes {
            changed |= pass.run(g)?;
        }
        if !changed {
            break;
        }
    }
    Ok(())
}
