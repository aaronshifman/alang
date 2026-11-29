//! L1 Task 9's checks over std's Map, which Task 12 makes opaque (with generate-via
//! `map-from-list` and canonical-via `map-to-list`). Until then they are ignored; alang-check's
//! tests/opaque.rs makes the same points with a self-contained opaque map.

use alang_check::{CheckConfig, CheckResult, Scope, Status, check};
use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn std_image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

fn by<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no result for {name}: {rs:?}"))
}

// Spec §9's review repros: valid maps only.
#[test]
#[ignore = "Task 12 makes std Map opaque"]
fn properties_over_maps_get_valid_maps() {
    let mut c = std_image();
    c.define(
        "(use std.map)\n(use std.list)
(law size-model (fn (m) (eq (map-size m) (length (map-to-list m)))))
(law has-round-trip (fn (m k v) (map-has k (map-put k v m))))
(law listed (fn (m) (eq (map-from-list (map-to-list m)) m)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cfg = CheckConfig {
        trials: 500,
        ..CheckConfig::default()
    };
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    for n in ["size-model", "has-round-trip", "listed"] {
        assert_eq!(by(&r, n).status, Status::Passed, "{n}: {:?}", by(&r, n));
    }
}

#[test]
#[ignore = "Task 12 makes std Map opaque"]
fn counterexamples_are_generate_via_source_and_paste_back() {
    let mut c = std_image();
    c.define("(use std.map)\n(law small (fn (m) (< (map-size m) 2)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("small".into()),
        &CheckConfig::default(),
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
