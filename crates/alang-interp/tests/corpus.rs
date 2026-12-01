#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

/// Every `tests/corpus/*.alang` is defined into a fresh codebase, and `(main)` must print
/// exactly the matching `.out` file. Plan 6 runs the same corpus as compiled binaries.
#[test]
fn corpus() {
    let dir = std::path::Path::new("tests/corpus");
    let mut ran = 0;
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
    {
        let src = std::fs::read_to_string(&path).unwrap();
        let expected = std::fs::read_to_string(path.with_extension("out")).unwrap();
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(&src)
            .unwrap_or_else(|ds| panic!("{}: {ds:#?}", path.display()));
        let cfg = Config {
            max_steps: 100_000_000,
            timeout: Duration::from_secs(60),
            check_leaks: true,
            no_reuse: true,
            ..Config::default()
        };
        let e = eval(&c, "(main)", &cfg).unwrap_or_else(|ds| panic!("{}: {ds:#?}", path.display()));
        assert_eq!(
            e.outcome,
            EvalOutcome::Value("unit".into()),
            "{}",
            path.display()
        );
        assert_eq!(e.stdout, expected, "{}", path.display());
        ran += 1;
    }
    // keep in sync with the llvm differential test's corpus count
    assert_eq!(ran, 22);
}

/// Not a correctness test: times `eval` of every corpus program (after defining it once), so
/// that changes to the run loop can be measured. Run with
/// `cargo test --release -p alang-interp --test corpus -- --ignored --nocapture corpus_eval_timing`.
#[test]
#[ignore]
fn corpus_eval_timing() {
    let dir = std::path::Path::new("tests/corpus");
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
        // The performance gate compares the pre-V7 programs only (V7 H36).
        .filter(|p| {
            !p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with("handlers_"))
        })
        .collect();
    entries.sort();
    let cfg = Config {
        max_steps: 1_000_000_000,
        timeout: Duration::from_secs(600),
        ..Config::default()
    };
    let mut total = Duration::ZERO;
    for path in entries {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(&std::fs::read_to_string(&path).unwrap()).unwrap();
        let start = std::time::Instant::now();
        for _ in 0..20 {
            eval(&c, "(main)", &cfg).unwrap();
        }
        let t = start.elapsed();
        total += t;
        println!("{:>10.1} ms  {}", t.as_secs_f64() * 1000.0, path.display());
    }
    println!(
        "{:>10.1} ms  total (20 runs each)",
        total.as_secs_f64() * 1000.0
    );
}
