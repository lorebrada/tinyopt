//! The examples in `examples/` optimize to the files in `examples/expected/`.
//! Regenerate an expected file with `cargo run -- examples/NAME.tir`.

use tinyopt::interp::run;
use tinyopt::parse::parse;
use tinyopt::pipeline::optimize;

fn check(name: &str, inputs: &[&[i64]]) {
    let dir = env!("CARGO_MANIFEST_DIR");
    let src = std::fs::read_to_string(format!("{dir}/examples/{name}.tir")).unwrap();
    let want = std::fs::read_to_string(format!("{dir}/examples/expected/{name}.tir")).unwrap();
    let f = parse(&src).unwrap();
    let g = optimize(&f).unwrap();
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
