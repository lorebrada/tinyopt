//! Differential testing: random programs must behave the same after every
//! pass, alone and in the full pipeline, and the result must stay valid SSA.

use tinyopt::gen::{random_args, random_function, GenConfig, Rng};
use tinyopt::interp::{run, Outcome};
use tinyopt::ir::Function;
use tinyopt::outssa;
use tinyopt::parse::parse;
use tinyopt::pipeline::{optimize, optimize_loops, ROUND};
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

impl Case {
    /// Like `check`, for code that is no longer in SSA form: well formed, no phis,
    /// same behaviour, and the same text after printing and parsing.
    fn check_conventional(&self, g: &Function, stage: &str) {
        let seed = self.seed;
        let f = &self.f;
        if let Err(e) = verify(g, false) {
            panic!("seed {seed}: invalid code after {stage}: {e}\n--- input\n{f}\n--- output\n{g}");
        }
        assert!(
            g.blocks.iter().all(|b| !b.insts.iter().any(|i| i.is_phi())),
            "seed {seed}: phis left after {stage}\n{g}"
        );
        for (args, want) in self.inputs.iter().zip(&self.expected) {
            let got = run(g, args, FUEL).unwrap();
            assert_eq!(
                (got.value, &got.output),
                (want.value, &want.output),
                "seed {seed}: behaviour changed after {stage} for {args:?}\n--- input\n{f}\n--- output\n{g}"
            );
        }
        let printed = g.to_string();
        assert_eq!(
            parse(&printed).unwrap().to_string(),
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

/// Loop-invariant code motion keeps behaviour and, over all the runs, saves
/// work, though a loop that runs zero times can pay for a hoisted instruction.
#[test]
fn loop_invariant_code_motion() {
    let cfg = GenConfig::default();
    let mut rng = Rng::new(4);
    let mut without = 0;
    let mut with = 0;
    let mut changed = 0;
    let mut slower_runs = 0;
    for seed in 0..programs() {
        let case = Case::new(20_000 + seed, &cfg, &mut rng);
        let plain = optimize(&case.f).unwrap();
        let hoisted = optimize_loops(&case.f).unwrap();
        case.check(&hoisted, "optimize_loops", false);
        if hoisted != plain {
            changed += 1;
        }
        for args in &case.inputs {
            let a = run(&plain, args, FUEL).unwrap().steps;
            let b = run(&hoisted, args, FUEL).unwrap().steps;
            without += a;
            with += b;
            slower_runs += usize::from(b > a);
        }
    }
    eprintln!(
        "licm changed {changed} programs; executed instructions {without} -> {with}; {slower_runs} runs got slower"
    );
    assert!(changed > 0 && with < without);
}

/// Out-of-SSA translation after the full pipeline, where copy propagation has
/// left phis that read each other (the swap problem) and phi values live past
/// the loop (the lost copy problem). Going back into SSA must work too.
#[test]
fn out_of_ssa_translation() {
    let mut cycles = 0;
    let mut split = 0;
    for (cfg, offset) in [
        (GenConfig::default(), 30_000),
        (
            GenConfig {
                params: 3,
                locals: 8,
                max_depth: 4,
                max_stmts: 8,
            },
            40_000,
        ),
    ] {
        let mut rng = Rng::new(offset);
        for seed in 0..programs() / 2 {
            let case = Case::new(offset + seed, &cfg, &mut rng);
            let mut g = optimize(&case.f).unwrap();
            let stats = outssa::translate(&mut g);
            cycles += stats.cycles;
            split += stats.split_edges;
            case.check_conventional(&g, "outssa");
            let again = construct(&g).unwrap();
            case.check(&again, "outssa then ssa", false);
        }
    }
    eprintln!("out-of-SSA: {split} critical edges split, {cycles} copy cycles broken");
    assert!(cycles > 0, "no program needed a swap");
}
