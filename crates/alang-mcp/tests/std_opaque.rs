//! L1's checks over std's Map, which is opaque (with generate-via `map-from-list` and
//! canonical-via `map-to-list`, Task 12). alang-check's tests/opaque.rs makes the same points
//! with a self-contained opaque map, as alang-check cannot use std.

use std::sync::{Mutex, OnceLock};
use std::time::Duration;

use alang_check::prove::{ProveConfig, prove_one};
use alang_check::{CheckConfig, CheckResult, ProofStatus, Scope, Status, check};
use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// How long a budget that ends as soon as its work is done (a check's trials, a proof) may
/// run: long, as the machine may be loaded (parallel test runs).
const WAIT: Duration = Duration::from_secs(120);

/// A fresh image with the embedded std installed, as `Worker::open` makes one: a snapshot of one
/// installed once for the whole binary (installing std takes seconds, many under load).
fn std_image() -> Codebase {
    static BASE: OnceLock<Mutex<Codebase>> = OnceLock::new();
    let base = BASE.get_or_init(|| {
        let mut c = Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        Mutex::new(c)
    });
    // A test that panicked while snapshotting leaves the base as it was: snapshot only reads.
    let base = base.lock().unwrap_or_else(|e| e.into_inner());
    base.snapshot().unwrap()
}

/// The default check, with a wall-clock budget the trials end long before (the default 2 s
/// left properties Unchecked under load) and per-trial timeouts to match; the step limit, which
/// does not depend on the clock, stays.
fn patient(trials: u32) -> CheckConfig {
    let d = CheckConfig::default();
    CheckConfig {
        trials,
        time: WAIT,
        trial: Config {
            timeout: WAIT,
            ..d.trial.clone()
        },
        ..d
    }
}

fn by<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no result for {name}: {rs:?}"))
}

// Spec §9's review repros: valid maps only.
#[test]
fn properties_over_maps_get_valid_maps() {
    let mut c = std_image();
    c.define(
        "(use std.map)\n(use std.list)
(law size-model (fn (m) (eq (map-size m) (length (map-to-list m)))))
(law has-round-trip (fn (m k v) (map-has k (map-put k v m))))
(law listed (fn (m) (eq (map-from-list (map-to-list m)) m)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cfg = patient(500);
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    for n in ["size-model", "has-round-trip", "listed"] {
        assert_eq!(by(&r, n).status, Status::Passed, "{n}: {:?}", by(&r, n));
    }
}

#[test]
fn counterexamples_are_generate_via_source_and_paste_back() {
    let mut c = std_image();
    c.define("(use std.map)\n(law small (fn (m) (< (map-size m) 2)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("small".into()),
        &patient(CheckConfig::default().trials),
    )
    .unwrap();
    let cx = r[0].counterexample.clone().unwrap().remove(0);
    assert!(cx.starts_with("(lib.std.map.map-from-list "), "{cx}");
    // Pasted back, it is still a counterexample.
    let e = eval(
        &c,
        &format!("(< (lib.std.map.map-size {cx}) 2)"),
        &Config::default(),
    )
    .unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("false".into()));
}

// A4 (Task 11) over std's Map: an input holding a Map inside another type and eq at Map are not
// attempted; mentioning Map otherwise is, and so (V5.1 item 2) is a Map input, through
// map-from-list (`std_prove_hof.rs`). Skipped without a solver.
#[test]
fn nested_opaque_inputs_and_canonical_eq_are_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = std_image();
    c.define(
        "(use std.map)
(law in-map (fn (ms) (match ms ((Nil) true) ((Cons m _) (>= (map-size m) 0)))))
(law eq-maps (fn (k) (eq (map-put k 1 map-empty) (map-put k 1 map-empty))))
(law size-only (fn (k) (eq (+ k (map-size map-empty)) k)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cfg = || ProveConfig {
        time: WAIT,
        ..ProveConfig::default()
    };
    let mut proof = |n: &str| prove_one(&mut c, n, cfg());
    let p = proof("in-map");
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason
            .as_deref()
            .unwrap_or_default()
            .starts_with("uses opaque type lib.std.map.Map"),
        "{p:?}"
    );
    let p = proof("eq-maps");
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason
            .as_deref()
            .unwrap_or_default()
            .contains("canonical-via"),
        "{p:?}"
    );
    // Mentioning the type is fine: eq at Int. (Not through map-put, which the prover declines
    // anyway: map-update takes a function.)
    let p = proof("size-only");
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}
