use std::io::Read;
use std::process::ExitCode;
use tinyopt::gen::{random_args, Rng};
use tinyopt::interp::{self, InterpError};
use tinyopt::ir::Function;
use tinyopt::parse::parse;
use tinyopt::pipeline::{optimize, Pass};
use tinyopt::verify::verify;

const USAGE: &str = "usage: tinyopt [options] <file.tir | ->

Read a function, optimize it, and print the result.

options:
  -p, --passes LIST   comma-separated passes to run in order, or `none`.
                      Default: ssa, then peephole,sccp,copyprop,gvn,copyprop,
                      dce,simplify repeated until nothing changes.
                      Passes: ssa peephole sccp copyprop gvn dce simplify
                      licm outssa (not in the default pipeline)
  -r, --run ARGS      run the input and the result on comma-separated
                      integer arguments and report both (on stderr)
  -c, --check N       run the input and the result on N random inputs and
                      fail if they ever disagree
  -s, --stats         print static instruction counts (on stderr)
  -h, --help          show this message
";

const FUEL: u64 = 10_000_000;

fn main() -> ExitCode {
    match real_main() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("tinyopt: {e}");
            ExitCode::FAILURE
        }
    }
}

fn parse_passes(list: &str) -> Result<Vec<Pass>, String> {
    if list == "none" {
        return Ok(Vec::new());
    }
    list.split(',')
        .map(|name| {
            Pass::from_name(name.trim()).ok_or_else(|| format!("unknown pass `{}`", name.trim()))
        })
        .collect()
}

fn parse_ints(list: &str) -> Result<Vec<i64>, String> {
    if list.trim().is_empty() {
        return Ok(Vec::new());
    }
    list.split(',')
        .map(|s| {
            s.trim()
                .parse::<i64>()
                .map_err(|_| format!("`{}` is not an integer", s.trim()))
        })
        .collect()
}

fn compare(
    before: &Function,
    after: &Function,
    args: &[i64],
) -> Result<Option<(u64, u64)>, String> {
    let a = match interp::run(before, args, FUEL) {
        Ok(a) => a,
        Err(InterpError::OutOfFuel(_)) => return Ok(None),
        Err(e) => return Err(format!("input program: {e}")),
    };
    let b = interp::run(after, args, FUEL).map_err(|e| format!("optimized program: {e}"))?;
    if (a.value, &a.output) != (b.value, &b.output) {
        return Err(format!(
            "behaviour changed for arguments {args:?}: returned {} and printed {:?} before, \
             returned {} and printed {:?} after",
            a.value, a.output, b.value, b.output
        ));
    }
    Ok(Some((a.steps, b.steps)))
}

fn real_main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mut file = None;
    let mut passes = None;
    let mut run_args = None;
    let mut check = None;
    let mut stats = false;
    while let Some(arg) = args.next() {
        let mut value = |name: &str| args.next().ok_or_else(|| format!("{name} needs a value"));
        match arg.as_str() {
            "-h" | "--help" => {
                print!("{USAGE}");
                return Ok(());
            }
            "-p" | "--passes" => passes = Some(parse_passes(&value("--passes")?)?),
            "-r" | "--run" => run_args = Some(parse_ints(&value("--run")?)?),
            "-c" | "--check" => {
                let n = value("--check")?;
                check = Some(
                    n.parse::<u64>()
                        .map_err(|_| format!("`{n}` is not a count"))?,
                );
            }
            "-s" | "--stats" => stats = true,
            a if a.starts_with('-') && a != "-" => {
                return Err(format!("unknown option `{a}`\n\n{USAGE}"));
            }
            _ => {
                if file.is_some() {
                    return Err("expected exactly one input file".to_string());
                }
                file = Some(arg);
            }
        }
    }
    let Some(file) = file else {
        return Err(format!("no input file\n\n{USAGE}"));
    };
    let src = if file == "-" {
        let mut s = String::new();
        std::io::stdin()
            .read_to_string(&mut s)
            .map_err(|e| format!("stdin: {e}"))?;
        s
    } else {
        std::fs::read_to_string(&file).map_err(|e| format!("{file}: {e}"))?
    };
    let input = parse(&src).map_err(|e| format!("{file}: {e}"))?;
    verify(&input, false).map_err(|e| format!("{file}: {e}"))?;

    let output = match passes {
        None => optimize(&input)?,
        Some(list) => {
            let mut f = input.clone();
            for pass in list {
                pass.run(&mut f)?;
            }
            f
        }
    };
    print!("{output}");

    if stats {
        eprintln!(
            "static instructions: {} -> {}",
            input.instruction_count(),
            output.instruction_count()
        );
    }
    if let Some(args) = run_args {
        match compare(&input, &output, &args)? {
            Some((before, after)) => {
                let r = interp::run(&output, &args, FUEL).map_err(|e| e.to_string())?;
                eprintln!(
                    "result: {} (printed {:?}); executed instructions: {before} -> {after}",
                    r.value, r.output
                );
            }
            None => eprintln!("the input program did not finish within {FUEL} steps"),
        }
    }
    if let Some(n) = check {
        let mut rng = Rng::new(0x5eed);
        let mut agreed = 0;
        for _ in 0..n {
            let args = random_args(&mut rng, &input);
            if compare(&input, &output, &args)?.is_some() {
                agreed += 1;
            }
        }
        eprintln!(
            "check: {agreed} of {n} random inputs agree ({} did not terminate in time)",
            n - agreed
        );
    }
    Ok(())
}
