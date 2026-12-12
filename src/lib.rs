//! tinyopt: a small SSA optimizer.
//!
//! The pipeline reads a function in a three-address textual IR, converts it to
//! SSA form, and runs classic scalar optimizations over it. A reference
//! interpreter executes the program before and after every pass, and the test
//! suite does that on thousands of random programs.
//!
//! ```
//! let src = "fn f(a) {\nentry:\n  x = add a, 0\n  y = mul x, 1\n  ret y\n}";
//! let f = tinyopt::parse::parse(src).unwrap();
//! let g = tinyopt::pipeline::optimize(&f).unwrap();
//! assert_eq!(g.to_string(), "fn f(a) {\nentry:\n  ret a\n}\n");
//! ```

pub mod cfg;
pub mod copyprop;
pub mod dce;
pub mod dom;
pub mod gen;
pub mod gvn;
pub mod interp;
pub mod ir;
pub mod licm;
pub mod outssa;
pub mod parse;
pub mod peephole;
pub mod pipeline;
mod print;
pub mod sccp;
pub mod simplify;
pub mod ssa;
pub mod verify;
