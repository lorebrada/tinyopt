# tinyopt

[![CI](https://github.com/lorebrada/tinyopt/actions/workflows/ci.yml/badge.svg)](https://github.com/lorebrada/tinyopt/actions/workflows/ci.yml)

A small optimizer for a three-address IR, written in Rust with no dependencies. It builds SSA form and runs the classic scalar passes over it: sparse conditional constant propagation, value numbering, copy propagation, dead code elimination and block merging. An interpreter runs every program before and after each pass, and the test suite does that on 20,000 random programs in CI.

It is meant to be read: each pass is a few hundred lines at most, follows the paper it comes from, and is checked against an interpreter rather than trusted because the output looks right.

## Example

`examples/sccp.tir`:

```
fn f(n) {
entry:
  x = copy 1
  flag = copy 0
  br head
head:
  c = lt n, 10
  cbr c, body, exit
body:
  cbr flag, never, cont
never:
  x = copy 2
  br cont
cont:
  n = add n, 1
  br head
exit:
  r = add x, 41
  ret r
}
```

```
$ cargo run -- examples/sccp.tir --stats --check 200
fn f(n) {
entry:
  br head
head:
  n.1 = phi [entry: n], [body: n.2]
  c.1 = lt n.1, 10
  cbr c.1, body, exit
body:
  n.2 = add n.1, 1
  br head
exit:
  ret 42
}
static instructions: 12 -> 7
check: 187 of 200 random inputs agree (13 did not terminate in time)
```

`x` is 2 only inside a branch on `flag`, and `flag` is always 0. Constant propagation on its own sees `x = phi(1, 2)` and gives up; unreachable code elimination on its own cannot delete the branch before it knows `flag`. Doing both at once proves that the function returns 42. The 13 inputs that "did not terminate in time" are values like `i64::MIN`, where the loop really does run for about 2^63 iterations.

## Passes

| Pass | What it does | Based on |
|---|---|---|
| `ssa` | Builds SSA form: phis on the iterated dominance frontier, pruned by liveness, then renaming over the dominator tree. | Cytron et al. 1991; Choi, Cytron and Ferrante 1991 |
| `peephole` | Folds constants and applies identities like `x + 0`, `x - x`, `x * 1`, `x == x`. | |
| `sccp` | Finds constants and unreachable blocks together, then deletes the blocks and turns branches on constants into jumps. | Wegman and Zadeck 1991 |
| `copyprop` | Replaces uses of copies with the copied value, and removes phis whose arguments are all the same value. | Braun et al. 2013 (trivial phis) |
| `gvn` | Dominator-based value numbering with a scoped hash table. Commutative operands are sorted and `a > b` becomes `b < a`, so `x + y` and `y + x` match. | Briggs, Cooper and Simpson 1997 |
| `dce` | Mark and sweep from the instructions that matter (prints and terminators), so dead cycles such as an unused loop counter go too. | |
| `simplify` | Merges a block into its predecessor when that predecessor jumps straight to it and it has no other predecessor. | |

Dominators come from the iterative algorithm of Cooper, Harvey and Kennedy (2001), and so do the dominance frontiers. The default pipeline converts to SSA and then repeats `peephole, sccp, copyprop, gvn, copyprop, dce, simplify` until nothing changes.

## How it is tested

- **Differential testing.** `src/gen.rs` generates random structured programs (assignments, prints, if/else, counted loops) with operands biased toward 0, -1, `i64::MIN`, `i64::MAX` and shift amounts near 64. Each program runs on four random inputs before and after every pass, on its own and inside the full pipeline. The return value and the printed output must match, the result must pass the SSA verifier, and printing then parsing must give back the same text. `cargo test` runs 1,000 programs; CI runs 20,000.
- **Never slower.** After the full pipeline, a program never executes more instructions than before. Over the 20,000 programs in CI, executed instructions drop from 7,047,994 to 4,475,314, which is 36.5% fewer. That measures this generator's programs, not real code.
- **Dominators against the definition.** On random graphs, `a` dominates `b` exactly when deleting `a` makes `b` unreachable.
- **Algebraic identities checked exhaustively.** Every peephole rule is evaluated on every combination of a set of edge-case values. This is why `x / x` is not simplified: `0 / 0` is -1 here.
- **Unit tests** for each pass, and golden files for the examples in `examples/expected/`.

## The IR

```
fn name(param, ...) {
label:
  x = add a, 1          # add sub mul div rem and or xor shl shr eq ne lt le gt ge
  y = copy x
  z = phi [label: v], [label: w]
  print y
  cbr c, then, else     # also: br label, ret value
}
```

Values are 64-bit integers, and every operation is total so that no instruction can trap. Arithmetic wraps. Division follows the RISC-V M extension: `x / 0 = -1`, `x % 0 = x`, and `i64::MIN / -1 = i64::MIN`. Shift amounts are taken modulo 64. A variable read before any assignment reads 0. The first block is the entry and nothing may branch to it. `print` is the only side effect.

## Usage

```
cargo run -- examples/gvn.tir                 # optimize and print
cargo run -- examples/gcd.tir -p ssa          # run chosen passes, in order
cargo run -- examples/gcd.tir --run 12,18     # interpret before and after
cargo run -- examples/sum.tir --check 1000    # compare on random inputs
cargo test                                    # unit, example and differential tests
```

## Layout

```
src/ir.rs        data structures and the operation semantics
src/parse.rs     parser; src/print.rs prints the same syntax back
src/cfg.rs       successors, predecessors, reverse postorder
src/dom.rs       dominator tree and dominance frontiers
src/ssa.rs       liveness and SSA construction
src/sccp.rs src/gvn.rs src/copyprop.rs src/dce.rs src/peephole.rs src/simplify.rs
src/verify.rs    structural and SSA checks
src/interp.rs    reference interpreter
src/gen.rs       random program generator
src/pipeline.rs  passes by name and the default pipeline
```

## Limitations

There is no memory, no calls and one function per file. There is no out-of-SSA translation or register allocation, so the output stays in SSA form and the interpreter runs it directly. Value numbering only removes redundancy along dominating paths: the same expression computed in both arms of an `if` stays, which would need partial redundancy elimination. There are no loop optimizations.

## References

- Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, F. Kenneth Zadeck. *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph.* TOPLAS 13(4), 1991.
- Jong-Deok Choi, Ron Cytron, Jeanne Ferrante. *Automatic Construction of Sparse Data Flow Evaluation Graphs.* POPL 1991.
- Mark N. Wegman, F. Kenneth Zadeck. *Constant Propagation with Conditional Branches.* TOPLAS 13(2), 1991.
- Preston Briggs, Keith D. Cooper, L. Taylor Simpson. *Value Numbering.* Software: Practice and Experience 27(6), 1997.
- Matthias Braun, Sebastian Buchwald, Sebastian Hack, Roland Leißa, Christoph Mallon, Andreas Zwinkau. *Simple and Efficient Construction of Static Single Assignment Form.* CC 2013.
- Keith D. Cooper, Timothy J. Harvey, Ken Kennedy. *A Simple, Fast Dominance Algorithm.* Rice University, 2001.

More papers in the same area, with checked links: [compiler-papers](https://github.com/lorebrada/compiler-papers).

## License

MIT
