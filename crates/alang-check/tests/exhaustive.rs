use std::time::Duration;

use alang_check::val::{Val, args_json};
use alang_check::{CheckConfig, CheckResult, Evidence, Scope, Seed, Status, check};
use alang_store::{CheckRecord, Codebase, MemberRef};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def rev-ref (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev-ref r) (Cons x (Nil)))))))";

const REV_SPEC: &str = "(spec rev : (forall (a) (-> (List a) (List a))) (prop matches (fn (xs) (eq (rev xs) (rev-ref xs)))))";

const FINITE: &str = "(law and-commutes (fn (a b) (eq (if a b false) (if b a false))))
(law options (fn (o) (match o ((None) true) ((Some b) (if b true (not b))))))
(law two (fn () (eq (+ 1 1) 2)))";

const ADDS_ZERO: &str = "(law adds-zero (fn (n) (eq (+ n 0) n)))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c.define(extra).unwrap();
    c
}

/// A per-trial timeout generous enough that a loaded machine cannot turn a verdict into a
/// timeout.
fn trial() -> alang_interp::Config {
    alang_interp::Config {
        timeout: Duration::from_secs(30),
        ..CheckConfig::default().trial
    }
}

fn exhaustive(time: Duration) -> CheckConfig {
    CheckConfig {
        time,
        exhaustive: true,
        trial: trial(),
        ..CheckConfig::default()
    }
}

fn run(c: &mut Codebase, scope: Scope, cfg: &CheckConfig) -> Vec<CheckResult> {
    check(c, &scope, cfg).unwrap()
}

fn by<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter().find(|r| r.property == name).unwrap()
}

fn member(c: &Codebase, name: &str) -> MemberRef {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

fn pass(prop: MemberRef, evidence: Evidence) -> CheckRecord {
    CheckRecord {
        prop,
        implementation: None,
        status: "passed".into(),
        trials: 10,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: evidence.as_str().into(),
        bound: evidence.bound(),
        complete: evidence.complete(),
        generator: alang_check::GENERATOR_VERSION,
    }
}

#[test]
fn a_wrong_function_is_caught_with_a_smallest_counterexample() {
    let mut c = cb(&format!("(def rev (fn (xs) xs))\n{REV_SPEC}"));
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(60)));
    assert_eq!(r[0].status, Status::Failed);
    // Lists of one element (and the empty list) pass; the first failure has two elements.
    let ce = &r[0].counterexample.as_ref().unwrap()[0];
    assert_eq!(ce.matches("Cons").count(), 2, "{ce}");
    assert_eq!(
        r[0].evidence,
        Some(Evidence::Exhaustive {
            bound: 2,
            complete: false
        })
    );
    assert_eq!(r[0].seed, 0);
    // It is remembered, like any counterexample.
    assert_eq!(
        c.counterexamples(member(&c, "rev/matches")).unwrap().len(),
        1
    );
}

#[test]
fn finite_inputs_close_and_examples_stay_examples() {
    let mut c = cb(FINITE);
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(60)));
    let and = by(&r, "and-commutes");
    assert_eq!(and.status, Status::Passed);
    assert_eq!(
        and.evidence,
        Some(Evidence::Exhaustive {
            bound: 0,
            complete: true
        })
    );
    assert_eq!(and.trials, 4);
    assert_eq!(and.status_text(), "passed (exhaustive, complete)");
    let opt = by(&r, "options");
    assert_eq!(
        opt.evidence,
        Some(Evidence::Exhaustive {
            bound: 1,
            complete: true
        })
    );
    assert_eq!(opt.trials, 3);
    let two = by(&r, "two");
    assert_eq!((two.evidence, two.trials), (Some(Evidence::Example), 1));
    assert_eq!(two.status_text(), "passed (example)");
}

/// Floats and chars are enumerated only partly (edge cases, a small alphabet), so a pass over
/// them is never `complete`: each of these laws is false on a value that is not enumerated.
#[test]
fn partly_enumerated_inputs_are_never_complete() {
    let mut c = cb("(law no-half (fn (x) (not (eq x 0.5))))
(law opt (fn (o) (match o ((None) true) ((Some c) (not (eq c #\\Q))))))");
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(20)));
    for name in ["no-half", "opt"] {
        let r = by(&r, name);
        assert!(
            !r.evidence.is_some_and(Evidence::complete),
            "{name}: {:?}",
            r.evidence
        );
        assert!(!r.status_text().contains("complete"), "{}", r.status_text());
    }
}

#[test]
fn infinite_inputs_deepen_until_the_time_runs_out() {
    let mut c = cb(ADDS_ZERO);
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(3)));
    assert_eq!(r[0].status, Status::Passed);
    let Some(Evidence::Exhaustive {
        bound,
        complete: false,
    }) = r[0].evidence
    else {
        panic!("{:?}", r[0]);
    };
    assert!(bound >= 1, "{bound}");
    assert_eq!(r[0].seed, 0);
    assert_eq!(r[0].status_text(), format!("passed (exhaustive ≤{bound})"));
}

#[test]
fn sampled_checks_keep_an_exhaustive_pass() {
    let mut c = cb(FINITE);
    run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(60)));
    let strong = Some(Evidence::Exhaustive {
        bound: 0,
        complete: true,
    });
    let sampled = CheckConfig {
        time: Duration::from_secs(60),
        trial: trial(),
        ..CheckConfig::default()
    };
    // Not re-run, and reported as cached.
    let r = run(&mut c, Scope::All, &sampled);
    assert_eq!(by(&r, "and-commutes").evidence, strong);
    // Re-run with a seed: the weaker pass leaves the cache alone and the stronger one is shown.
    let seeded = CheckConfig {
        seed: Seed::Fixed(3),
        ..sampled.clone()
    };
    let r = run(&mut c, Scope::Named("and-commutes".into()), &seeded);
    assert_eq!(r[0].evidence, strong);
    let rec = c
        .check_record(member(&c, "and-commutes"), None)
        .unwrap()
        .unwrap();
    assert_eq!((rec.evidence.as_str(), rec.complete), ("exhaustive", true));
    // A sampled pass is replaced by an exhaustive one.
    let mut c = cb(FINITE);
    let r = run(&mut c, Scope::Stale, &sampled);
    assert_eq!(by(&r, "and-commutes").evidence, Some(Evidence::Sampled));
    assert_eq!(
        by(&r, "and-commutes").status_text(),
        "passed (sampled, 100 trials)"
    );
    let r = run(
        &mut c,
        Scope::Named("and-commutes".into()),
        &exhaustive(Duration::from_secs(60)),
    );
    assert_eq!(r[0].evidence, strong);
}

#[test]
fn a_larger_bound_wins() {
    let mut c = cb(ADDS_ZERO);
    let m = member(&c, "adds-zero");
    let huge = Evidence::Exhaustive {
        bound: 1_000_000,
        complete: false,
    };
    c.record_check(&pass(m, huge)).unwrap();
    let r = run(&mut c, Scope::All, &exhaustive(Duration::from_millis(500)));
    assert_eq!(r[0].evidence, Some(huge));
    c.record_check(&pass(
        m,
        Evidence::Exhaustive {
            bound: 0,
            complete: false,
        },
    ))
    .unwrap();
    run(&mut c, Scope::All, &exhaustive(Duration::from_secs(3)));
    assert!(c.check_record(m, None).unwrap().unwrap().bound >= Some(1));
}

#[test]
fn a_failure_replaces_an_exhaustive_pass() {
    let mut c = cb("(law small (fn (n) (< n 3)))");
    let m = member(&c, "small");
    c.record_check(&pass(
        m,
        Evidence::Exhaustive {
            bound: 9,
            complete: true,
        },
    ))
    .unwrap();
    let cfg = CheckConfig {
        time: Duration::from_secs(60),
        seed: Seed::Fixed(1),
        trial: trial(),
        ..CheckConfig::default()
    };
    let r = run(&mut c, Scope::All, &cfg);
    assert_eq!(r[0].status, Status::Failed);
    assert_eq!(c.check_record(m, None).unwrap().unwrap().status, "failed");
}

#[test]
fn too_many_smallest_inputs_fall_back_to_sampling() {
    // Seven Floats (unannotated, they would be tested at Int): size 0 alone is 7^7 inputs, so
    // deepening cannot finish it and the rest of the time samples.
    let floats = "(Cons (the Float a) (Cons (the Float b) (Cons (the Float c) (Cons (the Float d) \
                  (Cons (the Float e) (Cons (the Float f) (Cons (the Float g) (Nil))))))))";
    let mut c = cb(&format!(
        "(law many (fn (a b c d e f g) (match {floats} ((Nil) false) ((Cons x r) true))))"
    ));
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(1)));
    assert_eq!(r[0].status, Status::Passed, "{:?}", r[0]);
    assert_eq!(r[0].evidence, Some(Evidence::Sampled));
}

#[test]
fn properties_share_the_time() {
    let mut c = cb(&format!(
        "{ADDS_ZERO}\n(law mul-one (fn (n) (eq (* n 1) n)))"
    ));
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(4)));
    for name in ["adds-zero", "mul-one"] {
        let r = by(&r, name);
        assert_eq!(r.status, Status::Passed, "{r:?}");
        let Some(Evidence::Exhaustive {
            bound,
            complete: false,
        }) = r.evidence
        else {
            panic!("{r:?}");
        };
        assert!(bound >= 1, "{name}: {bound}");
    }
}

#[test]
fn remembered_counterexamples_run_before_enumeration() {
    let mut c = cb("(law small (fn (n) (< n 3)))");
    let m = member(&c, "small");
    c.remember_counterexample(m, &args_json(&[Val::Int(200)]))
        .unwrap();
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(60)));
    assert_eq!(r[0].status, Status::Failed);
    assert_eq!(r[0].evidence, Some(Evidence::Sampled));
    assert_eq!(r[0].counterexample, Some(vec!["3".to_string()]));
    assert_ne!(r[0].seed, 0);
}

#[test]
fn an_exhaustive_budget_failure_is_recorded() {
    let mut c =
        cb("(def spin (fn (n) (spin n)))\n(law loops (fn (b) (the Bool (spin (if b 1 0)))))");
    let cfg = CheckConfig {
        trial: alang_interp::Config {
            max_steps: 10_000,
            ..trial()
        },
        ..exhaustive(Duration::from_secs(60))
    };
    let r = run(&mut c, Scope::Stale, &cfg);
    assert_eq!(r[0].status, Status::BudgetExceeded, "{:?}", r[0]);
    assert_eq!(
        r[0].evidence,
        Some(Evidence::Exhaustive {
            bound: 0,
            complete: false
        })
    );
    let rec = c.check_record(member(&c, "loops"), None).unwrap().unwrap();
    assert_eq!(rec.status, "budget_exceeded");
}

#[test]
fn discards_are_counted_over_enumerated_inputs() {
    // Of the four (a, b) inputs, the two with `a` false only pass through the precondition.
    let mut c = cb("(law implied (fn (a b) (if a (eq (the Bool b) b) true)))");
    let r = run(&mut c, Scope::Stale, &exhaustive(Duration::from_secs(60)));
    assert_eq!(
        r[0].evidence,
        Some(Evidence::Exhaustive {
            bound: 0,
            complete: true
        })
    );
    assert_eq!((r[0].trials, r[0].discarded), (4, Some(2)));
    let rec = c
        .check_record(member(&c, "implied"), None)
        .unwrap()
        .unwrap();
    assert_eq!(rec.discarded, Some(2));
}
