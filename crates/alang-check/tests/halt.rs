//! A halt (`trial.halt`, an MCP cancellation) is the deadline arriving early: what finished is
//! reported and cached, the rest is `unchecked`, and nothing cut short is a failure.

use std::time::{Duration, Instant};

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, Evidence, Scope, Status, check};
use alang_interp::{Config, Halt};
use alang_store::Codebase;

const LAWS: &str = "(law adds-zero (fn (n) (eq (+ n 0) n)))
(law and-commutes (fn (a b) (eq (if a b false) (if b a false))))
(law small (fn (n) (< n 50)))";

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    c
}

/// Per-trial limits generous enough that a loaded machine cannot turn a verdict into a
/// timeout, halted by `halt`.
fn trial(halt: &Halt) -> Config {
    Config {
        timeout: Duration::from_secs(30),
        halt: Some(halt.clone()),
        ..CheckConfig::default().trial
    }
}

fn cfg(halt: &Halt, exhaustive: bool, time: Duration) -> CheckConfig {
    CheckConfig {
        time,
        exhaustive,
        trial: trial(halt),
        ..CheckConfig::default()
    }
}

fn no_cancelled_rows(c: &Codebase) {
    let rows = c.cache_rows().unwrap();
    for r in &rows.checks {
        assert!(
            !r.fault
                .as_deref()
                .is_some_and(|f| f.starts_with("eval.cancelled")),
            "{r:?}"
        );
    }
}

#[test]
fn a_check_halted_before_it_starts_runs_and_records_nothing() {
    for exhaustive in [false, true] {
        let mut c = cb(LAWS);
        let before = c.cache_rows().unwrap();
        let h = Halt::new();
        h.request();
        let rs = check(
            &mut c,
            &Scope::All,
            &cfg(&h, exhaustive, Duration::from_secs(30)),
        )
        .unwrap();
        assert_eq!(rs.len(), 3, "{rs:#?}");
        for r in &rs {
            assert_eq!(
                r.status,
                Status::Unchecked,
                "exhaustive={exhaustive}: {r:#?}"
            );
        }
        assert_eq!(c.cache_rows().unwrap(), before, "exhaustive={exhaustive}");
    }
}

#[test]
fn a_halt_during_exhaustive_ends_it_early_without_failing() {
    let mut c = cb("(law int-refl (fn (n) (eq n n)))");
    let h = Halt::new();
    let later = h.clone();
    let halter = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(300));
        later.request();
    });
    let start = Instant::now();
    let rs = check(&mut c, &Scope::All, &cfg(&h, true, Duration::from_secs(30))).unwrap();
    let took = start.elapsed();
    halter.join().unwrap();
    assert!(took < Duration::from_secs(15), "took {took:?}");
    let r = &rs[0];
    match r.status {
        Status::Passed => assert!(
            matches!(
                r.evidence,
                Some(Evidence::Exhaustive {
                    complete: false,
                    ..
                })
            ),
            "{r:#?}"
        ),
        Status::Unchecked => {}
        _ => panic!("{r:#?}"),
    }
    no_cancelled_rows(&c);
}

#[test]
fn a_halted_adequacy_is_cancelled_and_records_nothing() {
    let mut c = cb("(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))");
    let before = c.cache_rows().unwrap();
    let h = Halt::new();
    h.request();
    let acfg = AdequacyConfig {
        check: cfg(&h, false, Duration::from_secs(30)),
        time: Duration::from_secs(30),
        ..AdequacyConfig::default()
    };
    let e = adequacy(&mut c, "sort", None, &acfg).unwrap_err();
    assert_eq!(e.code, "check.cancelled", "{e:?}");
    assert_eq!(c.cache_rows().unwrap(), before);
}

#[test]
fn a_halt_after_the_baseline_leaves_the_mutants_unrun() {
    let mut c = cb("(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))");
    // The baseline is then a cache hit, which needs no run.
    let free = Halt::new();
    let rs = check(
        &mut c,
        &Scope::All,
        &cfg(&free, false, Duration::from_secs(30)),
    )
    .unwrap();
    assert!(rs.iter().all(|r| r.status == Status::Passed), "{rs:#?}");
    let before = c.cache_rows().unwrap();
    let h = Halt::new();
    h.request();
    let acfg = AdequacyConfig {
        check: cfg(&h, false, Duration::from_secs(30)),
        time: Duration::from_secs(30),
        ..AdequacyConfig::default()
    };
    let a = adequacy(&mut c, "sort", None, &acfg).unwrap();
    assert_eq!(a.run, 0, "{a:#?}");
    assert!(a.unrun > 0, "{a:#?}");
    assert_eq!(c.cache_rows().unwrap(), before);
}
