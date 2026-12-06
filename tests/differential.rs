//! Differential testing: random programs must behave the same after every
//! pass, alone and in the full pipeline, and the result must stay valid SSA.

use tinyopt::gen::{random_args, random_function, GenConfig, Rng};
use tinyopt::interp::{run, Outcome};
use tinyopt::ir::Function;
use tinyopt::parse::parse;
use tinyopt::pipeline::{optimize, ROUND};
use tinyopt::ssa::construct;
use tinyopt::verify::verify;

const FUEL: u64 = 1_000_000;

fn programs() -> u64 {
    std::env::var("TINYOPT_PROGRAMS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1000)
}

struct Case {
    seed: u64,
    f: Function,
    inputs: Vec<Vec<i64>>,
    expected: Vec<Outcome>,
}

impl Case {
    fn new(seed: u64, cfg: &GenConfig, rng: &mut Rng) -> Case {
        let f = random_function(seed, cfg);
        verify(&f, false).unwrap();
        let inputs: Vec<Vec<i64>> = (0..4).map(|_| random_args(rng, &f)).collect();
        let expected = inputs
            .iter()
            .map(|a| run(&f, a, FUEL).expect("generated programs terminate"))
            .collect();
        Case {
            seed,
            f,
            inputs,
            expected,
        }
    }

    /// Check that `g` is valid SSA, behaves like the input, and prints and
    /// parses back to itself. With `final_output`, also check that it does not
    /// execute more instructions than the input. (Intermediate stages can:
    /// value numbering turns a merged phi, which is free, into a copy that is
    /// only deleted later.)
    fn check(&self, g: &Function, stage: &str, final_output: bool) {
        let seed = self.seed;
        let f = &self.f;
        if let Err(e) = verify(g, true) {
            panic!("seed {seed}: invalid SSA after {stage}: {e}\n--- input\n{f}\n--- output\n{g}");
        }
        for (args, want) in self.inputs.iter().zip(&self.expected) {
            let got = run(g, args, FUEL).unwrap();
            assert_eq!(
                (got.value, &got.output),
                (want.value, &want.output),
                "seed {seed}: behaviour changed after {stage} for {args:?}\n--- input\n{f}\n--- output\n{g}"
            );
            assert!(
                !final_output || got.steps <= want.steps,
                "seed {seed}: {stage} made the program slower ({} -> {} steps)",
                want.steps,
                got.steps
            );
        }
        let printed = g.to_string();
        let reparsed = parse(&printed)
            .unwrap_or_else(|e| panic!("seed {seed}: output does not parse: {e}\n{printed}"));
        assert_eq!(
            reparsed.to_string(),
            printed,
            "seed {seed}: print/parse round trip"
        );
    }
}

#[test]
fn every_pass_alone_preserves_behaviour() {
    let cfg = GenConfig::default();
    let mut rng = Rng::new(1);
    for seed in 0..programs() {
        let case = Case::new(seed, &cfg, &mut rng);
        let ssa = construct(&case.f).unwrap();
        case.check(&ssa, "ssa", false);
        for pass in ROUND {
            let mut g = ssa.clone();
            pass.run(&mut g).unwrap();
            case.check(&g, pass.name(), false);
        }
    }
}

#[test]
fn the_pipeline_preserves_behaviour_after_every_step() {
    let cfg = GenConfig::default();
    let mut rng = Rng::new(2);
    let mut steps_before = 0;
    let mut steps_after = 0;
    for seed in 0..programs() {
        let case = Case::new(seed, &cfg, &mut rng);
        let mut g = construct(&case.f).unwrap();
        for _ in 0..10 {
            let mut changed = false;
            for pass in ROUND {
                changed |= pass.run(&mut g).unwrap();
                case.check(&g, pass.name(), false);
            }
            if !changed {
                break;
            }
        }
        let opt = optimize(&case.f).unwrap();
        case.check(&opt, "optimize", true);
        assert_eq!(
            opt.to_string(),
            g.to_string(),
            "seed {seed}: optimize is deterministic"
        );
        for (args, want) in case.inputs.iter().zip(&case.expected) {
            steps_before += want.steps;
            steps_after += run(&opt, args, FUEL).unwrap().steps;
        }
    }
    eprintln!("executed instructions over all runs: {steps_before} -> {steps_after}");
    assert!(steps_after < steps_before);
}

#[test]
fn larger_programs_with_deeper_nesting() {
    let cfg = GenConfig {
        params: 3,
        locals: 8,
        max_depth: 4,
        max_stmts: 8,
    };
    let mut rng = Rng::new(3);
    for seed in 0..programs() / 5 {
        let case = Case::new(10_000 + seed, &cfg, &mut rng);
        let opt = optimize(&case.f).unwrap();
        case.check(&opt, "optimize", true);
    }
}
