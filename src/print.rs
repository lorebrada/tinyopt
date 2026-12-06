//! Printing functions back in the textual syntax accepted by [`crate::parse`].

use crate::ir::{Function, Inst, Operand, Terminator};
use std::fmt;

impl Function {
    fn op(&self, op: Operand) -> String {
        match op {
            Operand::Const(c) => c.to_string(),
            Operand::Var(v) => self.var_name(v).to_string(),
        }
    }

    fn inst_to_string(&self, inst: &Inst) -> String {
        match inst {
            Inst::Bin { dst, op, lhs, rhs } => format!(
                "{} = {} {}, {}",
                self.var_name(*dst),
                op.mnemonic(),
                self.op(*lhs),
                self.op(*rhs)
            ),
            Inst::Copy { dst, src } => format!("{} = copy {}", self.var_name(*dst), self.op(*src)),
            Inst::Phi { dst, args } => {
                let args: Vec<String> = args
                    .iter()
                    .map(|(b, v)| format!("[{}: {}]", self.blocks[b.0].name, self.op(*v)))
                    .collect();
                format!("{} = phi {}", self.var_name(*dst), args.join(", "))
            }
            Inst::Print { arg } => format!("print {}", self.op(*arg)),
        }
    }

    fn term_to_string(&self, term: &Terminator) -> String {
        match term {
            Terminator::Br(t) => format!("br {}", self.blocks[t.0].name),
            Terminator::Cbr {
                cond,
                then_bb,
                else_bb,
            } => format!(
                "cbr {}, {}, {}",
                self.op(*cond),
                self.blocks[then_bb.0].name,
                self.blocks[else_bb.0].name
            ),
            Terminator::Ret(v) => format!("ret {}", self.op(*v)),
        }
    }
}

impl fmt::Display for Function {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let params: Vec<&str> = self.params.iter().map(|p| self.var_name(*p)).collect();
        writeln!(f, "fn {}({}) {{", self.name, params.join(", "))?;
        for block in &self.blocks {
            writeln!(f, "{}:", block.name)?;
            for inst in &block.insts {
                writeln!(f, "  {}", self.inst_to_string(inst))?;
            }
            writeln!(f, "  {}", self.term_to_string(&block.term))?;
        }
        writeln!(f, "}}")
    }
}
