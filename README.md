# tinyopt

[![CI](https://github.com/lorebrada/tinyopt/actions/workflows/ci.yml/badge.svg)](https://github.com/lorebrada/tinyopt/actions/workflows/ci.yml)

A small optimizer for a three-address IR, written in Rust with no dependencies. It builds SSA form and runs the classic scalar passes over it: sparse conditional constant propagation, value numbering, copy propagation, dead code elimination and block merging. It can also hoist loop-invariant code and translate back out of SSA. An interpreter runs every program before and after each pass, and the test suite does that on 20,000 random programs in CI.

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
| `licm` | Finds natural loops from back edges and moves instructions whose operands do not change in the loop to its preheader, creating one if needed. Inner loops first. Not in the default pipeline (see below). | |
| `outssa` | Replaces phis with copies at the end of each predecessor. Critical edges are split first (the lost copy problem), and each parallel copy is ordered so no value is overwritten before it is read, with a temporary to break each cycle (the swap problem). | Briggs et al. 1998; Boissinot et al. 2009 |

Dominators come from the iterative algorithm of Cooper, Harvey and Kennedy (2001), and so do the dominance frontiers. The default pipeline converts to SSA and then repeats `peephole, sccp, copyprop, gvn, copyprop, dce, simplify` until nothing changes.

`licm` is left out of it on purpose. Every operation here is total, so hoisting can never introduce a trap, but it can add work: a hoisted instruction runs once each time control reaches the loop, even when the loop then runs zero times or never reaches that instruction. The default pipeline promises never to make a program execute more instructions, and LICM can break that promise.

Here is out-of-SSA on a loop that swaps two variables (`examples/swap.tir`). After copy propagation, the phis for `a` and `b` read each other, so copying one and then the other would lose a value:

```
$ cargo run -- examples/swap.tir -p ssa,copyprop,dce,outssa
...
body:
  n.2 = sub n.1, 1
  n.1 = copy n.2
  tmp = copy b.2
  b.2 = copy a.2
  a.2 = copy tmp
  br head
...
```

## How it is tested

- **Differential testing.** `src/gen.rs` generates random structured programs with operands biased toward 0, -1, `i64::MIN`, `i64::MAX` and shift amounts near 64. The programs contain assignments, prints, if/else, swaps and counted loops. Some `if`s have no `else`, which gives critical edges, and swaps inside loops become phis that read each other. Each program runs on four random inputs before and after every pass, on its own and inside the full pipeline. The return value and the printed output must match, the result must pass the SSA verifier, and printing then parsing must give back the same text. `cargo test` runs 1,000 programs; CI runs 20,000.
- **Never slower.** After the full pipeline, a program never executes more instructions than before. Over the 20,000 programs in CI, executed instructions drop from 4,427,804 to 2,610,504, which is 41.0% fewer. That measures this generator's programs, not real code.
- **LICM.** On another 20,000 programs, running `licm` after the pipeline (and the pipeline again after it) changes 2,016 of them. It cuts executed instructions from 2,555,836 to 2,497,382, which is 2.3% fewer. 314 of the 80,000 runs get slower: runs where a hoisted instruction would not have executed at all, because the loop ran zero times or never reached it.
- **Out-of-SSA.** 20,000 programs are optimized, translated out of SSA and run again. The result is then converted back into SSA and run once more, and both must behave like the input. Across them the translation splits 6,114 critical edges and breaks 950 copy cycles. The copy sequentialization also has its own test: 5,000 random parallel copies with permutations, chains and fan-out must leave the same values as copying all at once.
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
cargo run -- examples/licm.tir -p ssa,licm     # passes outside the default pipeline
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
src/licm.rs      natural loops and loop-invariant code motion
src/outssa.rs    out-of-SSA translation
src/verify.rs    structural and SSA checks
src/interp.rs    reference interpreter
src/gen.rs       random program generator
src/pipeline.rs  passes by name and the default pipeline
```

## Limitations

There is no memory, no calls and one function per file. The default output stays in SSA form and the interpreter runs it directly. `outssa` leaves every copy it inserts, since there is no coalescing and no register allocation. Value numbering only removes redundancy along dominating paths: the same expression computed in both arms of an `if` stays, which would need partial redundancy elimination. LICM is the only loop optimization, and it does not rotate loops, which is what it would take to hoist without risking the zero-trip cost.

## References

- Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, F. Kenneth Zadeck. *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph.* TOPLAS 13(4), 1991.
- Jong-Deok Choi, Ron Cytron, Jeanne Ferrante. *Automatic Construction of Sparse Data Flow Evaluation Graphs.* POPL 1991.
- Mark N. Wegman, F. Kenneth Zadeck. *Constant Propagation with Conditional Branches.* TOPLAS 13(2), 1991.
- Preston Briggs, Keith D. Cooper, L. Taylor Simpson. *Value Numbering.* Software: Practice and Experience 27(6), 1997.
- Matthias Braun, Sebastian Buchwald, Sebastian Hack, Roland Leißa, Christoph Mallon, Andreas Zwinkau. *Simple and Efficient Construction of Static Single Assignment Form.* CC 2013.
- Keith D. Cooper, Timothy J. Harvey, Ken Kennedy. *A Simple, Fast Dominance Algorithm.* Rice University, 2001.
- Preston Briggs, Keith D. Cooper, Timothy J. Harvey, L. Taylor Simpson. *Practical Improvements to the Construction and Destruction of Static Single Assignment Form.* Software: Practice and Experience 28(8), 1998.
- Benoit Boissinot, Alain Darte, Fabrice Rastello, Benoît Dupont de Dinechin, Christophe Guillon. *Revisiting Out-of-SSA Translation for Correctness, Code Quality, and Efficiency.* CGO 2009.

More papers in the same area, with checked links: [compiler-papers](https://github.com/lorebrada/compiler-papers).

## License

MIT
