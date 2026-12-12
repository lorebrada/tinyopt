//! The examples in `examples/` optimize to the files in `examples/expected/`.
//! Regenerate an expected file with `cargo run -- examples/NAME.tir`, adding
//! `-p` and the passes for the examples of passes outside the default pipeline.

use tinyopt::interp::run;
use tinyopt::ir::Function;
use tinyopt::parse::parse;
use tinyopt::pipeline::{optimize, Pass};

fn check(name: &str, inputs: &[&[i64]]) {
    check_with(name, inputs, |f| optimize(f).unwrap());
}

fn check_passes(name: &str, passes: &[Pass], inputs: &[&[i64]]) {
    check_with(name, inputs, |f| {
        let mut g = f.clone();
        for p in passes {
            p.run(&mut g).unwrap();
        }
        g
    });
}

fn check_with(name: &str, inputs: &[&[i64]], transform: impl Fn(&Function) -> Function) {
    let dir = env!("CARGO_MANIFEST_DIR");
    let src = std::fs::read_to_string(format!("{dir}/examples/{name}.tir")).unwrap();
    let want = std::fs::read_to_string(format!("{dir}/examples/expected/{name}.tir")).unwrap();
    let f = parse(&src).unwrap();
    let g = transform(&f);
    assert_eq!(g.to_string(), want, "examples/{name}.tir");
    for args in inputs {
        let a = run(&f, args, 1_000_000).unwrap();
        let b = run(&g, args, 1_000_000).unwrap();
        assert_eq!((a.value, a.output), (b.value, b.output), "{name} {args:?}");
    }
}

#[test]
fn gcd() {
    check("gcd", &[&[12, 18], &[17, 5], &[0, 9], &[-12, 8]]);
}

#[test]
fn sccp() {
    check("sccp", &[&[0], &[9], &[10], &[-3]]);
}

#[test]
fn gvn() {
    check("gvn", &[&[1, 2], &[-5, 2], &[i64::MAX, 1]]);
}

#[test]
fn sum() {
    check("sum", &[&[0], &[1], &[10], &[100]]);
}

#[test]
fn swap() {
    check_passes(
        "swap",
        &[Pass::Ssa, Pass::CopyProp, Pass::Dce, Pass::OutOfSsa],
        &[&[0], &[1], &[2], &[7]],
    );
}

#[test]
fn licm() {
    check_passes(
        "licm",
        &[Pass::Ssa, Pass::Licm],
        &[&[3, 4, 10], &[3, 4, 0], &[-1, 9, 5]],
    );
}
