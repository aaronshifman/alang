//! Cached verdicts and the sampler version (N5a A2).

use alang_check::{CheckConfig, GENERATOR_VERSION, Scope, Status, cached, check};
use alang_store::Codebase;

/// A sampled pass recorded by an older sampler is not reused: the property runs again (N5a A2).
#[test]
fn a_sampled_pass_from_an_older_generator_runs_again() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law l (fn (x) (eq x x)))").unwrap();
    let cfg = CheckConfig::default();
    let first = check(&mut c, &Scope::Named("l".into()), &cfg).unwrap();
    assert_eq!(first[0].status, Status::Passed);
    let p = c.props().unwrap().remove(0).member;
    let mut r = c.check_record(p, None).unwrap().unwrap();
    assert_eq!(r.evidence, "sampled");
    assert_eq!(r.generator, GENERATOR_VERSION);
    r.generator = 0;
    r.seed = 12345; // a marker: a re-run records its own seed
    c.record_check(&r).unwrap();
    check(&mut c, &Scope::All, &cfg).unwrap();
    let again = c.check_record(p, None).unwrap().unwrap();
    assert_eq!(again.generator, GENERATOR_VERSION);
    assert_ne!(again.seed, 12345);
}

/// Only sampled verdicts depend on the sampler: an example (a property without inputs) recorded
/// before N5a is still reused.
#[test]
fn an_example_from_an_older_generator_is_kept() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law z (fn () (eq (+ 1 1) 2)))").unwrap();
    let cfg = CheckConfig::default();
    check(&mut c, &Scope::Named("z".into()), &cfg).unwrap();
    let p = c.props().unwrap().remove(0).member;
    let mut r = c.check_record(p, None).unwrap().unwrap();
    assert_eq!(r.evidence, "example");
    r.generator = 0;
    r.seed = 12345; // a marker: a re-run records a fresh seed
    c.record_check(&r).unwrap();
    check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(c.check_record(p, None).unwrap().unwrap(), r);
}

/// A sampled failure by an older generator still stands: its counterexample fails whatever drew
/// it, so reading it back reports the failure, not an unchecked property.
#[test]
fn a_sampled_failure_from_an_older_generator_is_kept() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law small (fn (n) (< n 5)))").unwrap();
    let cfg = CheckConfig::default();
    let first = check(&mut c, &Scope::Named("small".into()), &cfg).unwrap();
    assert_eq!(first[0].status, Status::Failed);
    let p = c.props().unwrap().remove(0).member;
    let mut r = c.check_record(p, None).unwrap().unwrap();
    assert_eq!(
        (r.status.as_str(), r.evidence.as_str()),
        ("failed", "sampled")
    );
    let ce = r.counterexample.clone();
    assert!(ce.is_some());
    r.generator = 0;
    c.record_check(&r).unwrap();
    let known = cached(&c, "small").unwrap();
    assert_eq!(known[0].status, Status::Failed, "{known:#?}");
    assert!(known[0].counterexample.is_some(), "{known:#?}");
    check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(c.check_record(p, None).unwrap().unwrap(), r);
    assert_eq!(c.check_record(p, None).unwrap().unwrap().counterexample, ce);
}
