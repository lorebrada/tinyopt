//! The intermediate representation.
//!
//! A [`Function`] is a list of basic blocks. Block 0 is the entry block. Each
//! block holds a list of instructions and ends in exactly one terminator.
//! Values are 64-bit signed integers and every operation is total, so an
//! instruction can never trap: this keeps every optimization free to delete or
//! move pure instructions.
//!
//! The same data structure is used before and after SSA construction. Before
//! SSA a variable may be assigned many times and may be read before it is
//! assigned, in which case it reads 0. After SSA every variable has exactly one
//! definition and phi instructions merge values at join points.

use std::collections::HashMap;

/// Index of a basic block inside [`Function::blocks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub usize);

/// Index of a variable inside [`Function::vars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Var(pub usize);

/// An instruction operand: an integer constant or a variable.
///
/// The derived ordering puts constants before variables. Value numbering uses
/// it to put the operands of commutative operations in a canonical order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Operand {
    Const(i64),
    Var(Var),
}

impl Operand {
    pub fn as_var(self) -> Option<Var> {
        match self {
            Operand::Var(v) => Some(v),
            Operand::Const(_) => None,
        }
    }

    pub fn as_const(self) -> Option<i64> {
        match self {
            Operand::Const(c) => Some(c),
            Operand::Var(_) => None,
        }
    }
}

/// Binary operations. Comparisons produce 1 for true and 0 for false.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    pub const ALL: [BinOp; 16] = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
    ];

    pub fn mnemonic(self) -> &'static str {
        match self {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            BinOp::Rem => "rem",
            BinOp::And => "and",
            BinOp::Or => "or",
            BinOp::Xor => "xor",
            BinOp::Shl => "shl",
            BinOp::Shr => "shr",
            BinOp::Eq => "eq",
            BinOp::Ne => "ne",
            BinOp::Lt => "lt",
            BinOp::Le => "le",
            BinOp::Gt => "gt",
            BinOp::Ge => "ge",
        }
    }

    pub fn from_mnemonic(s: &str) -> Option<BinOp> {
        BinOp::ALL.iter().copied().find(|op| op.mnemonic() == s)
    }

    /// `a op b == b op a` for every `a` and `b`.
    pub fn is_commutative(self) -> bool {
        matches!(
            self,
            BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Eq | BinOp::Ne
        )
    }

    /// Evaluate the operation.
    ///
    /// Arithmetic wraps on overflow. Division follows the RISC-V M extension so
    /// that it is total: `x / 0 == -1`, `x % 0 == x`, and
    /// `i64::MIN / -1 == i64::MIN` with remainder 0. Shift amounts are taken
    /// modulo 64 and `shr` is an arithmetic shift.
    pub fn eval(self, a: i64, b: i64) -> i64 {
        match self {
            BinOp::Add => a.wrapping_add(b),
            BinOp::Sub => a.wrapping_sub(b),
            BinOp::Mul => a.wrapping_mul(b),
            BinOp::Div => {
                if b == 0 {
                    -1
                } else {
                    a.wrapping_div(b)
                }
            }
            BinOp::Rem => {
                if b == 0 {
                    a
                } else {
                    a.wrapping_rem(b)
                }
            }
            BinOp::And => a & b,
            BinOp::Or => a | b,
            BinOp::Xor => a ^ b,
            BinOp::Shl => a.wrapping_shl((b & 63) as u32),
            BinOp::Shr => a.wrapping_shr((b & 63) as u32),
            BinOp::Eq => i64::from(a == b),
            BinOp::Ne => i64::from(a != b),
            BinOp::Lt => i64::from(a < b),
            BinOp::Le => i64::from(a <= b),
            BinOp::Gt => i64::from(a > b),
            BinOp::Ge => i64::from(a >= b),
        }
    }
}

/// A non-terminating instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inst {
    /// `dst = op lhs, rhs`
    Bin {
        dst: Var,
        op: BinOp,
        lhs: Operand,
        rhs: Operand,
    },
    /// `dst = copy src`
    Copy { dst: Var, src: Operand },
    /// `dst = phi [pred: value], ...`, one argument per predecessor block.
    Phi {
        dst: Var,
        args: Vec<(BlockId, Operand)>,
    },
    /// `print arg`: the only instruction with an observable side effect.
    Print { arg: Operand },
}

impl Inst {
    /// The variable this instruction defines, if any.
    pub fn dst(&self) -> Option<Var> {
        match self {
            Inst::Bin { dst, .. } | Inst::Copy { dst, .. } | Inst::Phi { dst, .. } => Some(*dst),
            Inst::Print { .. } => None,
        }
    }

    pub fn operands(&self) -> Vec<Operand> {
        match self {
            Inst::Bin { lhs, rhs, .. } => vec![*lhs, *rhs],
            Inst::Copy { src, .. } => vec![*src],
            Inst::Phi { args, .. } => args.iter().map(|(_, op)| *op).collect(),
            Inst::Print { arg } => vec![*arg],
        }
    }

    pub fn operands_mut(&mut self) -> Vec<&mut Operand> {
        match self {
            Inst::Bin { lhs, rhs, .. } => vec![lhs, rhs],
            Inst::Copy { src, .. } => vec![src],
            Inst::Phi { args, .. } => args.iter_mut().map(|(_, op)| op).collect(),
            Inst::Print { arg } => vec![arg],
        }
    }

    pub fn is_phi(&self) -> bool {
        matches!(self, Inst::Phi { .. })
    }

    /// Pure instructions can be removed when their result is unused.
    pub fn is_pure(&self) -> bool {
        !matches!(self, Inst::Print { .. })
    }
}

/// The instruction that ends a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    /// `br target`
    Br(BlockId),
    /// `cbr cond, then_bb, else_bb`: jump to `then_bb` if `cond != 0`.
    Cbr {
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
    },
    /// `ret value`
    Ret(Operand),
}

impl Terminator {
    /// Distinct successor blocks, in order.
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Terminator::Br(t) => vec![*t],
            Terminator::Cbr {
                then_bb, else_bb, ..
            } => {
                if then_bb == else_bb {
                    vec![*then_bb]
                } else {
                    vec![*then_bb, *else_bb]
                }
            }
            Terminator::Ret(_) => vec![],
        }
    }

    pub fn targets_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            Terminator::Br(t) => vec![t],
            Terminator::Cbr {
                then_bb, else_bb, ..
            } => vec![then_bb, else_bb],
            Terminator::Ret(_) => vec![],
        }
    }

    pub fn operands(&self) -> Vec<Operand> {
        match self {
            Terminator::Br(_) => vec![],
            Terminator::Cbr { cond, .. } => vec![*cond],
            Terminator::Ret(v) => vec![*v],
        }
    }

    pub fn operands_mut(&mut self) -> Vec<&mut Operand> {
        match self {
            Terminator::Br(_) => vec![],
            Terminator::Cbr { cond, .. } => vec![cond],
            Terminator::Ret(v) => vec![v],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub name: String,
    pub insts: Vec<Inst>,
    pub term: Terminator,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub params: Vec<Var>,
    /// Variable names, indexed by [`Var`]. Names are unique.
    pub vars: Vec<String>,
    pub blocks: Vec<Block>,
}

impl Function {
    pub const ENTRY: BlockId = BlockId(0);

    pub fn new(name: impl Into<String>) -> Function {
        Function {
            name: name.into(),
            params: Vec::new(),
            vars: Vec::new(),
            blocks: Vec::new(),
        }
    }

    pub fn add_var(&mut self, name: impl Into<String>) -> Var {
        self.vars.push(name.into());
        Var(self.vars.len() - 1)
    }

    pub fn var_name(&self, v: Var) -> &str {
        &self.vars[v.0]
    }

    pub fn block(&self, b: BlockId) -> &Block {
        &self.blocks[b.0]
    }

    pub fn block_mut(&mut self, b: BlockId) -> &mut Block {
        &mut self.blocks[b.0]
    }

    /// Static instruction count, terminators included.
    pub fn instruction_count(&self) -> usize {
        self.blocks.iter().map(|b| b.insts.len() + 1).sum()
    }

    /// Replace every use of a variable in `map` with its mapped operand.
    ///
    /// Chains such as `a -> b -> 3` are followed to the end. Returns true if
    /// any operand changed.
    pub fn replace_uses(&mut self, map: &HashMap<Var, Operand>) -> bool {
        if map.is_empty() {
            return false;
        }
        let mut changed = false;
        for block in &mut self.blocks {
            for inst in &mut block.insts {
                for op in inst.operands_mut() {
                    let new = resolve(map, *op);
                    if new != *op {
                        *op = new;
                        changed = true;
                    }
                }
            }
            for op in block.term.operands_mut() {
                let new = resolve(map, *op);
                if new != *op {
                    *op = new;
                    changed = true;
                }
            }
        }
        changed
    }

    /// Keep only the blocks with `keep[i] == true`, renumbering the rest.
    ///
    /// Phi arguments that come from removed blocks are dropped. The entry
    /// block must be kept, and no kept block may branch to a removed one.
    pub fn retain_blocks(&mut self, keep: &[bool]) {
        assert_eq!(keep.len(), self.blocks.len());
        assert!(keep[0], "the entry block cannot be removed");
        let mut remap = vec![None; self.blocks.len()];
        let mut next = 0;
        for (i, &k) in keep.iter().enumerate() {
            if k {
                remap[i] = Some(BlockId(next));
                next += 1;
            }
        }
        let old = std::mem::take(&mut self.blocks);
        for (i, mut block) in old.into_iter().enumerate() {
            if !keep[i] {
                continue;
            }
            for t in block.term.targets_mut() {
                *t = remap[t.0].expect("a kept block branches to a removed block");
            }
            for inst in &mut block.insts {
                if let Inst::Phi { args, .. } = inst {
                    args.retain(|(p, _)| remap[p.0].is_some());
                    for (p, _) in args.iter_mut() {
                        *p = remap[p.0].expect("filtered above");
                    }
                }
            }
            self.blocks.push(block);
        }
    }
}

/// Follow `map` from `op` until reaching an operand that is not remapped.
pub fn resolve(map: &HashMap<Var, Operand>, mut op: Operand) -> Operand {
    let mut steps = 0;
    while let Operand::Var(v) = op {
        match map.get(&v) {
            Some(&next) if next != op && steps <= map.len() => {
                op = next;
                steps += 1;
            }
            _ => break,
        }
    }
    op
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn division_is_total() {
        assert_eq!(BinOp::Div.eval(7, 0), -1);
        assert_eq!(BinOp::Rem.eval(7, 0), 7);
        assert_eq!(BinOp::Div.eval(i64::MIN, -1), i64::MIN);
        assert_eq!(BinOp::Rem.eval(i64::MIN, -1), 0);
        assert_eq!(BinOp::Div.eval(-7, 2), -3);
        assert_eq!(BinOp::Rem.eval(-7, 2), -1);
    }

    #[test]
    fn shifts_use_the_low_six_bits() {
        assert_eq!(BinOp::Shl.eval(1, 64), 1);
        assert_eq!(BinOp::Shl.eval(1, 65), 2);
        assert_eq!(BinOp::Shr.eval(-8, 1), -4);
    }

    #[test]
    fn mnemonics_round_trip() {
        for op in BinOp::ALL {
            assert_eq!(BinOp::from_mnemonic(op.mnemonic()), Some(op));
        }
    }

    #[test]
    fn commutative_ops_really_commute() {
        let samples = [i64::MIN, -7, -1, 0, 1, 2, 13, i64::MAX];
        for op in BinOp::ALL.into_iter().filter(|op| op.is_commutative()) {
            for a in samples {
                for b in samples {
                    assert_eq!(op.eval(a, b), op.eval(b, a), "{op:?} {a} {b}");
                }
            }
        }
    }

    #[test]
    fn resolve_follows_chains() {
        let mut map = HashMap::new();
        map.insert(Var(0), Operand::Var(Var(1)));
        map.insert(Var(1), Operand::Const(3));
        assert_eq!(resolve(&map, Operand::Var(Var(0))), Operand::Const(3));
        assert_eq!(resolve(&map, Operand::Var(Var(2))), Operand::Var(Var(2)));
    }
}
