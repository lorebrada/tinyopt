//! A reference interpreter.
//!
//! Every pass is checked by running the program before and after it on the
//! same inputs and comparing the result: the return value and the sequence of
//! printed values. The interpreter runs both SSA and non-SSA code. Phis at the
//! top of a block are evaluated in parallel, using the block control came
//! from.

use crate::ir::{BlockId, Function, Inst, Operand, Terminator};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// The returned value.
    pub value: i64,
    /// Values printed with `print`, in order.
    pub output: Vec<i64>,
    /// Executed instructions and terminators. Phis are not counted.
    pub steps: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterpError {
    Arity { expected: usize, got: usize },
    OutOfFuel(u64),
    MissingPhiArgument { block: String },
}

impl fmt::Display for InterpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InterpError::Arity { expected, got } => {
                write!(f, "expected {expected} arguments, got {got}")
            }
            InterpError::OutOfFuel(n) => write!(f, "stopped after {n} steps"),
            InterpError::MissingPhiArgument { block } => {
                write!(
                    f,
                    "a phi in `{block}` has no argument for the incoming edge"
                )
            }
        }
    }
}

impl std::error::Error for InterpError {}

/// Run `f` on `args`, executing at most `fuel` steps.
pub fn run(f: &Function, args: &[i64], fuel: u64) -> Result<Outcome, InterpError> {
    if args.len() != f.params.len() {
        return Err(InterpError::Arity {
            expected: f.params.len(),
            got: args.len(),
        });
    }
    let mut env = vec![0i64; f.vars.len()];
    for (p, a) in f.params.iter().zip(args) {
        env[p.0] = *a;
    }
    let val = |env: &[i64], op: Operand| match op {
        Operand::Const(c) => c,
        Operand::Var(v) => env[v.0],
    };
    let mut output = Vec::new();
    let mut steps: u64 = 0;
    let mut prev: Option<BlockId> = None;
    let mut cur = Function::ENTRY;
    let mut phi_values: Vec<(usize, i64)> = Vec::new();
    loop {
        let block = &f.blocks[cur.0];
        phi_values.clear();
        let mut first = 0;
        for inst in &block.insts {
            let Inst::Phi { dst, args } = inst else { break };
            let missing = || InterpError::MissingPhiArgument {
                block: block.name.clone(),
            };
            let from = prev.ok_or_else(missing)?;
            let (_, op) = args.iter().find(|(p, _)| *p == from).ok_or_else(missing)?;
            phi_values.push((dst.0, val(&env, *op)));
            first += 1;
        }
        for &(d, v) in &phi_values {
            env[d] = v;
        }
        for inst in &block.insts[first..] {
            steps += 1;
            if steps > fuel {
                return Err(InterpError::OutOfFuel(fuel));
            }
            match inst {
                Inst::Bin { dst, op, lhs, rhs } => {
                    env[dst.0] = op.eval(val(&env, *lhs), val(&env, *rhs));
                }
                Inst::Copy { dst, src } => env[dst.0] = val(&env, *src),
                Inst::Print { arg } => output.push(val(&env, *arg)),
                Inst::Phi { .. } => {
                    return Err(InterpError::MissingPhiArgument {
                        block: block.name.clone(),
                    })
                }
            }
        }
        steps += 1;
        if steps > fuel {
            return Err(InterpError::OutOfFuel(fuel));
        }
        let next = match &block.term {
            Terminator::Br(t) => *t,
            Terminator::Cbr {
                cond,
                then_bb,
                else_bb,
            } => {
                if val(&env, *cond) != 0 {
                    *then_bb
                } else {
                    *else_bb
                }
            }
            Terminator::Ret(v) => {
                return Ok(Outcome {
                    value: val(&env, *v),
                    output,
                    steps,
                })
            }
        };
        prev = Some(cur);
        cur = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse;

    #[test]
    fn gcd() {
        let f = parse("fn gcd(a, b) {\nentry:\n  br loop\nloop:\n  done = eq b, 0\n  cbr done, exit, body\nbody:\n  t = rem a, b\n  a = copy b\n  b = copy t\n  br loop\nexit:\n  ret a\n}").unwrap();
        assert_eq!(run(&f, &[12, 18], 1000).unwrap().value, 6);
        assert_eq!(run(&f, &[17, 5], 1000).unwrap().value, 1);
        assert_eq!(
            run(&f, &[1], 1000),
            Err(InterpError::Arity {
                expected: 2,
                got: 1
            })
        );
    }

    #[test]
    fn phis_read_their_inputs_in_parallel() {
        // Swap x and y on every iteration; sequential phis would lose a value.
        let f = parse(
            "fn f() {\nentry:\n  br head\nhead:\n  x = phi [entry: 1], [body: y]\n  y = phi [entry: 2], [body: x]\n  i = phi [entry: 0], [body: j]\n  c = lt i, 3\n  cbr c, body, exit\nbody:\n  j = add i, 1\n  br head\nexit:\n  print x\n  ret y\n}",
        )
        .unwrap();
        let out = run(&f, &[], 1000).unwrap();
        assert_eq!(out.output, vec![2]);
        assert_eq!(out.value, 1);
    }

    #[test]
    fn infinite_loops_run_out_of_fuel() {
        let f = parse("fn f() {\nentry:\n  br l\nl:\n  br l\n}").unwrap();
        assert_eq!(run(&f, &[], 50), Err(InterpError::OutOfFuel(50)));
    }
}
