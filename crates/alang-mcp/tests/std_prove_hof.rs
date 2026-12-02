//! std's higher-order specs (V5.1 P-1): `fold`, `filter` and `fold-right` with lambda
//! arguments are specialised per lambda, so their props are attempted and proved.

use std::time::Duration;

use alang_check::ProofStatus;
use alang_check::prove::{ProveConfig, prove_one};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// Runs `f` on a thread with the worker's stack: checking needs deep recursion.
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(alang_mcp::worker::STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

#[test]
fn std_fold_and_filter_specs_are_attempted_and_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    big_stack(|| {
        let mut c = image();
        let cfg = ProveConfig {
            time: Duration::from_secs(20),
            ..ProveConfig::default()
        };
        for name in [
            "lib.std.list.fold/nil",
            "lib.std.list.fold/cons",
            "lib.std.list.filter/cons",
            "lib.std.list.fold-right-rebuilds",
        ] {
            let p = prove_one(&mut c, name, cfg.clone());
            assert_eq!(p.status, ProofStatus::Proved, "{name}: {p:?}");
        }
    });
}
