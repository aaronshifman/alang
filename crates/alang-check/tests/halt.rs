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
    // Each trial counts down from 5000, so the enumeration runs until its time (or the halt),
    // never reaching its node limit first.
    let mut c = cb(&format!(
        "{COUNT}\n(law slow (fn (n) (eq (+ n (count 5000)) n)))"
    ));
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
    let row = c.check_record(member(&c, "slow"), None).unwrap();
    match r.status {
        // The layers that finished are reported and recorded, as at the deadline.
        Status::Passed => {
            assert!(
                matches!(
                    r.evidence,
                    Some(Evidence::Exhaustive {
                        complete: false,
                        ..
                    })
                ),
                "{r:#?}"
            );
            let row = row.expect("the bounded pass is recorded");
            assert_eq!(
                (row.evidence.as_str(), row.complete, row.trials),
                ("exhaustive", false, r.trials),
                "{row:?}"
            );
        }
        Status::Unchecked => assert!(row.is_none(), "{row:?}"),
        _ => panic!("{r:#?}"),
    }
    no_cancelled_rows(&c);
}

/// A countdown, to make each trial of a property slow.
const COUNT: &str = "(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))";

fn member(c: &Codebase, name: &str) -> alang_store::MemberRef {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

/// A halt that lands after one property finished: a second connection to the same image waits
/// for that property's row, then requests the halt while the next property runs.
#[test]
fn a_halt_keeps_the_properties_that_finished() {
    let dir = std::env::temp_dir().join(format!("alang-check-halt-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("code.db");
    let mut c = Codebase::open(&path).unwrap();
    c.define(&format!(
        "{COUNT}\n(law a-fast (fn (b) (eq (not (not b)) b)))\n\
         (law b-slow (fn (n) (eq (+ n (count 5000)) n)))"
    ))
    .unwrap();
    let fast = member(&c, "a-fast");
    let h = Halt::new();
    let later = h.clone();
    let watched = path.clone();
    let halter = std::thread::spawn(move || {
        let other = Codebase::open(&watched).unwrap();
        let give_up = Instant::now() + Duration::from_secs(60);
        while other.check_record(fast, None).unwrap().is_none() {
            assert!(Instant::now() < give_up, "a-fast was never recorded");
            std::thread::sleep(Duration::from_millis(5));
        }
        later.request();
    });
    let start = Instant::now();
    let rs = check(&mut c, &Scope::All, &cfg(&h, true, Duration::from_secs(60))).unwrap();
    let took = start.elapsed();
    halter.join().unwrap();
    assert!(took < Duration::from_secs(30), "took {took:?}");
    let by = |n: &str| rs.iter().find(|r| r.property == n).unwrap();
    let a = by("a-fast");
    assert_eq!(a.status, Status::Passed, "{a:#?}");
    assert_eq!(
        a.evidence,
        Some(Evidence::Exhaustive {
            bound: 0,
            complete: true
        }),
        "{a:#?}"
    );
    let row = c.check_record(fast, None).unwrap().unwrap();
    assert_eq!((row.status.as_str(), row.complete), ("passed", true));
    let b = by("b-slow");
    assert!(
        matches!(b.status, Status::Passed | Status::Unchecked),
        "{b:#?}"
    );
    no_cancelled_rows(&c);
    drop(c);
    let _ = std::fs::remove_dir_all(&dir);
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
    assert_eq!(
        a.warning.as_deref(),
        Some("the check was cancelled before any mutant ran"),
        "{a:#?}"
    );
    assert_eq!(c.cache_rows().unwrap(), before);
}
