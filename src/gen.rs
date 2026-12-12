//! Random program generation for differential testing.
//!
//! Programs are built from structured statements (assignments, prints,
//! if/else, swaps and counted loops) and lowered to blocks, so every generated
//! program terminates and has a reducible CFG. Operands are biased toward
//! values that tend to break optimizers: 0, -1, `i64::MIN`, `i64::MAX` and
//! shift amounts near 64. Variables are sometimes read before they are
//! assigned, to exercise the "reads 0" rule.
//!
//! Two shapes are there for out-of-SSA translation. An `if` without `else`
//! branches straight to its join block, a critical edge. A swap of two
//! variables inside a loop leaves, after copy propagation, loop phis that read
//! each other.

use crate::ir::{BinOp, Block, BlockId, Function, Inst, Operand, Terminator, Var};

/// xorshift64* (Vigna, 2016). Small, deterministic and good enough for tests.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        r.next_u64();
        r
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Uniform in `0..n` (n > 0), up to negligible modulo bias.
    pub fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }

    pub fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }

    /// A value that is often a small integer and sometimes an edge case.
    pub fn interesting_i64(&mut self) -> i64 {
        const EDGES: [i64; 8] = [0, 1, -1, 2, 63, 64, i64::MIN, i64::MAX];
        match self.below(10) {
            0 | 1 => EDGES[self.below(EDGES.len() as u64) as usize],
            2 => self.next_u64() as i64,
            _ => self.below(21) as i64 - 5,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GenConfig {
    pub params: usize,
    pub locals: usize,
    pub max_depth: usize,
    pub max_stmts: usize,
}

impl Default for GenConfig {
    fn default() -> Self {
        GenConfig {
            params: 2,
            locals: 5,
            max_depth: 3,
            max_stmts: 6,
        }
    }
}

struct Builder<'a> {
    f: Function,
    cur: usize,
    rng: &'a mut Rng,
    readable: Vec<Var>,
    writable: Vec<Var>,
    free_counters: Vec<Var>,
    temps: usize,
    cfg: GenConfig,
}

impl Builder<'_> {
    fn new_block(&mut self, prefix: &str) -> usize {
        let id = self.f.blocks.len();
        self.f.blocks.push(Block {
            name: format!("{prefix}{id}"),
            insts: Vec::new(),
            term: Terminator::Ret(Operand::Const(0)),
        });
        id
    }

    fn emit(&mut self, inst: Inst) {
        self.f.blocks[self.cur].insts.push(inst);
    }

    fn finish(&mut self, term: Terminator) {
        self.f.blocks[self.cur].term = term;
    }

    fn operand(&mut self) -> Operand {
        if self.rng.chance(70) {
            let i = self.rng.below(self.readable.len() as u64) as usize;
            Operand::Var(self.readable[i])
        } else {
            Operand::Const(self.rng.interesting_i64())
        }
    }

    fn assign(&mut self) {
        let dst = self.writable[self.rng.below(self.writable.len() as u64) as usize];
        if self.rng.chance(15) {
            let src = self.operand();
            self.emit(Inst::Copy { dst, src });
        } else {
            let op = BinOp::ALL[self.rng.below(BinOp::ALL.len() as u64) as usize];
            let lhs = self.operand();
            let rhs = self.operand();
            self.emit(Inst::Bin { dst, op, lhs, rhs });
        }
    }

    fn statements(&mut self, depth: usize) {
        let n = 1 + self.rng.below(self.cfg.max_stmts as u64);
        for _ in 0..n {
            self.statement(depth);
        }
    }

    fn statement(&mut self, depth: usize) {
        let roll = self.rng.below(100);
        let nested = depth < self.cfg.max_depth;
        if roll < 50 || (!nested && roll >= 62) {
            self.assign();
        } else if roll < 62 {
            let arg = self.operand();
            self.emit(Inst::Print { arg });
        } else if roll < 80 {
            let cond = self.operand();
            let then_bb = self.new_block("then");
            if self.rng.chance(30) {
                // No else: the false edge goes straight to the join.
                let join = self.new_block("join");
                self.finish(Terminator::Cbr {
                    cond,
                    then_bb: BlockId(then_bb),
                    else_bb: BlockId(join),
                });
                self.cur = then_bb;
                self.statements(depth + 1);
                self.finish(Terminator::Br(BlockId(join)));
                self.cur = join;
                return;
            }
            let else_bb = self.new_block("else");
            let join = self.new_block("join");
            self.finish(Terminator::Cbr {
                cond,
                then_bb: BlockId(then_bb),
                else_bb: BlockId(else_bb),
            });
            self.cur = then_bb;
            self.statements(depth + 1);
            self.finish(Terminator::Br(BlockId(join)));
            self.cur = else_bb;
            if self.rng.chance(60) {
                self.statements(depth + 1);
            }
            self.finish(Terminator::Br(BlockId(join)));
            self.cur = join;
        } else if roll < 86 && self.writable.len() >= 2 {
            // tmp = x; x = y; y = tmp
            let x = self.writable[self.rng.below(self.writable.len() as u64) as usize];
            let y = loop {
                let y = self.writable[self.rng.below(self.writable.len() as u64) as usize];
                if y != x {
                    break y;
                }
            };
            let tmp = self.f.add_var(format!("t{}", self.temps));
            self.temps += 1;
            self.emit(Inst::Copy {
                dst: tmp,
                src: Operand::Var(x),
            });
            self.emit(Inst::Copy {
                dst: x,
                src: Operand::Var(y),
            });
            self.emit(Inst::Copy {
                dst: y,
                src: Operand::Var(tmp),
            });
        } else if let Some(counter) = self.free_counters.pop() {
            // counter = k; while counter > 0 { body; counter -= 1 }
            let trips = self.rng.below(5) as i64;
            self.emit(Inst::Copy {
                dst: counter,
                src: Operand::Const(trips),
            });
            let head = self.new_block("loop");
            let body = self.new_block("body");
            let exit = self.new_block("exit");
            self.finish(Terminator::Br(BlockId(head)));
            self.cur = head;
            let t = self.f.add_var(format!("t{}", self.temps));
            self.temps += 1;
            self.emit(Inst::Bin {
                dst: t,
                op: BinOp::Gt,
                lhs: Operand::Var(counter),
                rhs: Operand::Const(0),
            });
            self.finish(Terminator::Cbr {
                cond: Operand::Var(t),
                then_bb: BlockId(body),
                else_bb: BlockId(exit),
            });
            self.cur = body;
            self.statements(depth + 1);
            self.emit(Inst::Bin {
                dst: counter,
                op: BinOp::Sub,
                lhs: Operand::Var(counter),
                rhs: Operand::Const(1),
            });
            self.finish(Terminator::Br(BlockId(head)));
            self.cur = exit;
            self.free_counters.push(counter);
        } else {
            self.assign();
        }
    }
}

/// Generate a random function. The same seed always gives the same program.
pub fn random_function(seed: u64, cfg: &GenConfig) -> Function {
    let mut rng = Rng::new(seed);
    let mut f = Function::new(format!("gen{seed}"));
    let mut readable = Vec::new();
    let mut writable = Vec::new();
    for i in 0..cfg.params {
        let v = f.add_var(format!("p{i}"));
        f.params.push(v);
        readable.push(v);
        writable.push(v);
    }
    for i in 0..cfg.locals.max(1) {
        let v = f.add_var(format!("v{i}"));
        readable.push(v);
        writable.push(v);
    }
    let mut counters = Vec::new();
    for i in 0..cfg.max_depth {
        let v = f.add_var(format!("c{i}"));
        readable.push(v);
        counters.push(v);
    }
    let mut b = Builder {
        f,
        cur: 0,
        rng: &mut rng,
        readable,
        writable,
        free_counters: counters,
        temps: 0,
        cfg: cfg.clone(),
    };
    b.new_block("entry");
    b.statements(0);
    let ret = b.operand();
    b.finish(Terminator::Ret(ret));
    b.f
}

/// Random arguments for `f`.
pub fn random_args(rng: &mut Rng, f: &Function) -> Vec<i64> {
    (0..f.params.len()).map(|_| rng.interesting_i64()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::run;
    use crate::verify::verify;

    #[test]
    fn generated_programs_are_valid_and_terminate() {
        let cfg = GenConfig::default();
        for seed in 0..200 {
            let f = random_function(seed, &cfg);
            verify(&f, false).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{f}"));
            let args = vec![3; f.params.len()];
            run(&f, &args, 1_000_000).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        }
    }

    #[test]
    fn generation_is_deterministic() {
        let cfg = GenConfig::default();
        assert_eq!(random_function(42, &cfg), random_function(42, &cfg));
    }
}
