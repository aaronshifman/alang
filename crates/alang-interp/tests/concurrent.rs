#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

/// Every `tests/concurrent/*.alang` program must print its `.out` file under 50 scheduler seeds,
/// and leak nothing. C3 runs the same corpus natively with ALANG_THREADS=1 and 8. Each program
/// runs on its own thread, so the corpus doesn't serialise behind one test. `tls_stress` is
/// native-only (it needs a TLS echo server's port and CA as arguments; N6 Task 12): alang-llvm's
/// stress.rs and scripts/sanitize-linux.sh run it. So is `http_stress`: it uses std.http, and this
/// corpus's codebases hold no std (N7a Task 15). alang-mcp's tests/http_stress.rs and
/// scripts/sanitize-linux.sh run it.
#[test]
fn concurrent_corpus() {
    let dir = std::path::Path::new("tests/concurrent");
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
        .filter(|p| {
            p.file_stem()
                .is_some_and(|s| s != "tls_stress" && s != "http_stress")
        })
        .collect();
    entries.sort();
    std::thread::scope(|s| {
        for path in &entries {
            s.spawn(move || run_program(path));
        }
    });
    assert_eq!(entries.len(), 16);
}

fn run_program(path: &std::path::Path) {
    let src = std::fs::read_to_string(path).unwrap();
    let expected = std::fs::read_to_string(path.with_extension("out")).unwrap();
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&src)
        .unwrap_or_else(|ds| panic!("{}: {ds:#?}", path.display()));
    for seed in 0..50 {
        let cfg = Config {
            seed,
            max_steps: 100_000_000,
            timeout: Duration::from_secs(60),
            check_leaks: true,
            no_reuse: true,
            ..Config::default()
        };
        let e = eval(&c, "(main)", &cfg)
            .unwrap_or_else(|ds| panic!("{} seed {seed}: {ds:#?}", path.display()));
        assert_eq!(
            e.outcome,
            EvalOutcome::Value("unit".into()),
            "{}",
            path.display()
        );
        assert_eq!(e.stdout, expected, "{} seed {seed}", path.display());
    }
}
