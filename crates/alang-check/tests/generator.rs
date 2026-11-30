//! Cached verdicts and the sampler version (N5a A2).

use alang_check::{CheckConfig, GENERATOR_VERSION, Scope, Status, check};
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
    r.trials = 3; // a marker: a re-run records the configured trials
    c.record_check(&r).unwrap();
    check(&mut c, &Scope::All, &cfg).unwrap();
    let again = c.check_record(p, None).unwrap().unwrap();
    assert_eq!(again.generator, GENERATOR_VERSION);
    assert_ne!(again.trials, 3);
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
