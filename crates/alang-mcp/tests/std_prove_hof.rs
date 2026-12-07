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

/// V5.1 item 2: a law over std's opaque `Map` input is attempted through its generate-via
/// (`map-from-list`, a `fold` with a lambda). Recorded rather than required to prove: it is
/// proved, undecided (V5.1 Task 9: induction on the list timed out at 20 s), or not attempted
/// for a reason inside `lib.std.map`; never refuted, and never not attempted for the opaque
/// input.
#[test]
fn a_law_over_a_std_map_input_is_attempted_through_generate_via() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    big_stack(|| {
        let mut c = image();
        c.define(
            "(law get-after-put (fn (m k v)
  (eq (lib.std.map.map-get k (lib.std.map.map-put k v m)) (Some v))))",
        )
        .unwrap_or_else(|d| panic!("{d:?}"));
        // Mono itself: the program, or a reason inside `lib.std.map`.
        let law = c
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == "get-after-put")
            .unwrap();
        if let Err(why) = alang_smt::mono::property(&c, law.member, &law.name, None) {
            assert!(
                why.0.contains("lib.std.map") && !why.0.starts_with("uses opaque type"),
                "{why:?}"
            );
        }
        let cfg = ProveConfig {
            time: Duration::from_secs(3),
            ..ProveConfig::default()
        };
        let p = prove_one(&mut c, "get-after-put", cfg);
        let why = p.reason.as_deref().unwrap_or_default();
        let ok = match p.status {
            ProofStatus::Proved | ProofStatus::Timeout => true,
            ProofStatus::Unknown => !why.starts_with("internal"),
            ProofStatus::NotAttempted => {
                why.contains("lib.std.map") && !why.starts_with("uses opaque type")
            }
            _ => false,
        };
        assert!(ok, "{p:?}");
    });
}
