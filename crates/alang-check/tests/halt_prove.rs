//! A halt (`trial.halt`, an MCP cancellation) during `check` with `prove`: the attempt stops at
//! once, solver query included, and is a `timeout` proof with the reason `cancelled`. It is
//! never cached and never a refutation.

use std::time::{Duration, Instant};

use alang_check::prove::{ProofStatus, ProveConfig};
use alang_check::{CheckConfig, Scope, Status, check};
use alang_interp::{Config, Halt};
use alang_store::{Codebase, MemberRef};

/// False, at a = 2147483647, b = 2147483629 (their product is the 62-bit semiprime), but
/// sampling never finds that: to refute it the solver must factor, and z3 takes over a minute.
/// The tests that halt an attempt on it depend on z3 being that slow (as do three in
/// alang-mcp's tests/prove.rs); a z3 that factors it quickly would refute it first.
const HARD: &str = "(law no-factors (fn (a b)
  (not (if (< 1 a) (if (< 1 b) (if (< a 4294967296) (if (< b 4294967296)
    (eq (* a b) 4611685975477714963) false) false) false) false))))";

const EASY: &str = "(law adds-zero (fn (n) (eq (+ n 0) n)))";

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    c
}

fn member(c: &Codebase, name: &str) -> MemberRef {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

/// A check that proves with a minute for each property, halted by `halt`.
fn cfg(halt: &Halt) -> CheckConfig {
    CheckConfig {
        time: Duration::from_secs(120),
        trial: Config {
            timeout: Duration::from_secs(30),
            halt: Some(halt.clone()),
            ..CheckConfig::default().trial
        },
        prove: Some(ProveConfig {
            time: Duration::from_secs(60),
            ..ProveConfig::default()
        }),
        ..CheckConfig::default()
    }
}

#[test]
fn a_halted_prove_returns_promptly_and_stores_no_proof() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(HARD);
    // Sampled first, without proving, so that the halt below lands in the solver query.
    let plain = CheckConfig {
        time: Duration::from_secs(60),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::All, &plain).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:#?}");
    let before = c.cache_rows().unwrap();
    let h = Halt::new();
    let later = h.clone();
    let halter = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        later.request();
    });
    let start = Instant::now();
    let rs = check(&mut c, &Scope::All, &cfg(&h)).unwrap();
    let took = start.elapsed();
    halter.join().unwrap();
    assert!(took < Duration::from_secs(10), "took {took:?}");
    let r = &rs[0];
    // The cached pass stands: the cancelled attempt neither refutes nor proves it.
    assert_eq!(r.status, Status::Passed, "{r:#?}");
    assert_eq!(r.counterexample, None, "{r:#?}");
    let proof = r.proof.as_ref().expect("an attempt was made");
    assert_eq!(proof.status, ProofStatus::Timeout, "{proof:?}");
    assert_eq!(proof.reason.as_deref(), Some("cancelled"), "{proof:?}");
    assert_eq!(
        c.proof_record(member(&c, "no-factors"), None).unwrap(),
        None
    );
    assert_eq!(c.cache_rows().unwrap(), before);
}

#[test]
fn a_prove_halted_before_it_starts_attempts_nothing() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(EASY);
    // A cached pass, which a proving check would attempt.
    check(&mut c, &Scope::All, &CheckConfig::default()).unwrap();
    let before = c.cache_rows().unwrap();
    let h = Halt::new();
    h.request();
    let start = Instant::now();
    let rs = check(&mut c, &Scope::All, &cfg(&h)).unwrap();
    assert!(start.elapsed() < Duration::from_secs(10));
    let r = &rs[0];
    assert_eq!(r.status, Status::Passed, "{r:#?}");
    let proof = r.proof.as_ref().expect("the attempt is reported");
    assert_eq!(
        (proof.status, proof.reason.as_deref()),
        (ProofStatus::Timeout, Some("cancelled")),
        "{proof:?}"
    );
    assert_eq!(c.proof_record(member(&c, "adds-zero"), None).unwrap(), None);
    assert_eq!(c.cache_rows().unwrap(), before);
    // Unhalted, the same check proves it and stores the proof.
    let rs = check(&mut c, &Scope::All, &cfg(&Halt::new())).unwrap();
    assert_eq!(
        rs[0].proof.as_ref().map(|p| p.status),
        Some(ProofStatus::Proved),
        "{rs:#?}"
    );
    assert!(
        c.proof_record(member(&c, "adds-zero"), None)
            .unwrap()
            .is_some()
    );
}

#[test]
fn a_halt_between_properties_leaves_the_rest_unchecked_and_unproved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Nothing cached: the hard law is sampled and then attempted until the halt; the easy one,
    // after it, is never run.
    let mut c = cb(&format!(
        "{HARD}\n(law z-adds-zero (fn (n) (eq (+ n 0) n)))"
    ));
    let h = Halt::new();
    let later = h.clone();
    let halter = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(1500));
        later.request();
    });
    let start = Instant::now();
    let rs = check(&mut c, &Scope::All, &cfg(&h)).unwrap();
    let took = start.elapsed();
    halter.join().unwrap();
    assert!(took < Duration::from_secs(15), "took {took:?}");
    for r in &rs {
        assert_ne!(r.status, Status::Failed, "{r:#?}");
        if let Some(p) = &r.proof {
            assert_ne!(p.status, ProofStatus::Refuted, "{r:#?}");
            assert_ne!(p.status, ProofStatus::Proved, "{r:#?}");
        }
    }
    let easy = rs.iter().find(|r| r.property == "z-adds-zero").unwrap();
    assert_eq!(easy.status, Status::Unchecked, "{easy:#?}");
    for name in ["no-factors", "z-adds-zero"] {
        assert_eq!(c.proof_record(member(&c, name), None).unwrap(), None);
    }
}
