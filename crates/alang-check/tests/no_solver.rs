//! Paths without `prove` never start a solver (spec §6): plain `check` in every scope,
//! `cached_all`, a definition and its mutation check, and adequacy (whose mutants a proof says
//! nothing about), even when adequacy's check config asks for proving.
//!
//! One test in its own binary, so the process-wide prover count is this test's alone.

mod common;

use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::prove::{ProveConfig, provers_made};
use alang_check::{CheckConfig, Scope, cached_all, check};
use alang_store::Kind;
use common::cb;

#[test]
fn only_prove_starts_a_solver() {
    // A fake solver that leaves a marker whenever it is started (even for `--version`).
    let dir = std::env::temp_dir().join(format!(
        "alang-no-solver-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let marker = dir.join("started");
    let script = dir.join("fake-z3");
    std::fs::write(
        &script,
        format!(
            "#!/bin/sh\ntouch '{}'\necho 'Z3 version 4.8.0 - 64 bit'\n",
            marker.display()
        ),
    )
    .unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let fake = || ProveConfig {
        solver: Some(script.to_str().unwrap().into()),
        time: Duration::from_secs(5),
        ..ProveConfig::default()
    };

    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))
(spec max : (-> Int Int Int) (prop upper (fn (a b) (>= (max a b) a))))");
    let before = provers_made();
    let plain = CheckConfig {
        time: Duration::from_secs(60),
        ..Default::default()
    };
    for scope in [
        Scope::All,
        Scope::Stale,
        Scope::touched([(Kind::Law, "max-comm")]),
    ] {
        check(&mut c, &scope, &plain).unwrap();
    }
    cached_all(&c).unwrap();
    // A definition, then the mutation check a surface runs after it.
    let d = c.define("(def min (fn (a b) (if (< a b) a b)))").unwrap();
    let touched = Scope::touched(d.items.iter().map(|i| (i.kind, i.name.as_str())));
    check(&mut c, &touched, &plain).unwrap();
    // Adequacy ignores its check config's `prove`.
    let acfg = AdequacyConfig {
        check: CheckConfig {
            prove: Some(fake()),
            ..Default::default()
        },
        time: Duration::from_secs(60),
        ..AdequacyConfig::default()
    };
    adequacy(&mut c, "max", None, &acfg).unwrap();
    assert_eq!(provers_made(), before, "a path without prove made a prover");
    assert!(!marker.exists(), "a path without prove started the solver");

    // The control: check with prove does start it.
    check(
        &mut c,
        &Scope::Named("max-comm".into()),
        &CheckConfig {
            prove: Some(fake()),
            ..plain.clone()
        },
    )
    .unwrap();
    assert_eq!(provers_made(), before + 1);
    assert!(
        marker.exists(),
        "check with prove did not start the fake solver"
    );
    std::fs::remove_dir_all(&dir).unwrap();
}
