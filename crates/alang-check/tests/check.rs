use std::time::{Duration, Instant};

use alang_check::val::{Val, args_json};
use alang_check::{CheckConfig, Scope, Seed, Status, cached, check};
use alang_interp::Config;
use alang_store::Codebase;

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def rev-ref (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev-ref r) (Cons x (Nil)))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

const REV_SPEC: &str = "(spec rev : (forall (a) (-> (List a) (List a))) (prop matches (fn (xs) (eq (rev xs) (rev-ref xs)))))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    if !extra.is_empty() {
        c.define(extra).unwrap();
    }
    c
}

/// The default config with generous deadlines, so that a slow machine never turns a verdict
/// into `Unchecked`, or a step-budget fault into `eval.timeout`. Tests of the deadline set
/// `time` themselves.
fn generous() -> CheckConfig {
    let d = CheckConfig::default();
    CheckConfig {
        time: Duration::from_secs(60),
        trial: Config {
            timeout: Duration::from_secs(30),
            ..d.trial
        },
        ..d
    }
}

fn run(c: &mut Codebase, scope: Scope) -> Vec<alang_check::CheckResult> {
    check(c, &scope, &generous()).unwrap()
}

#[test]
fn a_passing_spec_is_cached() {
    let mut c = cb(&format!("(def rev (fn (xs) (rev-ref xs)))\n{REV_SPEC}"));
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r.len(), 1);
    assert_eq!(
        (r[0].property.as_str(), r[0].status, r[0].trials),
        ("rev/matches", Status::Passed, 100)
    );
    assert!(run(&mut c, Scope::Stale).is_empty());
    let all = run(&mut c, Scope::All);
    assert_eq!(all[0].status, Status::Passed);
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_failing_spec_shrinks_and_goes_to_todo() {
    let mut c = cb(&format!("(def rev (fn (xs) xs))\n{REV_SPEC}"));
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].status, Status::Failed);
    let ce = &r[0].counterexample.as_ref().unwrap()[0];
    assert_eq!(ce.matches("Cons").count(), 2, "{ce}");
    let todo = c.todo().unwrap();
    assert_eq!(todo[0].reason, "spec.failed: rev/matches");
}

#[test]
fn remembered_counterexamples_run_first() {
    let mut c = cb(&format!("(def rev (fn (xs) xs))\n{REV_SPEC}"));
    run(&mut c, Scope::Stale);
    c.update("rev", "(def rev (fn (xs) (rev-ref xs)))").unwrap();
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
    // A different wrong implementation: caught by the remembered input before any generated one.
    c.update("rev", "(def rev (fn (ys) (match ys ((Nil) (Nil)) (_ ys))))")
        .unwrap();
    let r = run(&mut c, Scope::Stale);
    assert_eq!((r[0].status, r[0].trials), (Status::Failed, 0));
}

#[test]
fn shrinks_ints_to_the_boundary() {
    let mut c = cb("(law small (fn (n) (< n 101)))");
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].status, Status::Failed);
    assert_eq!(r[0].counterexample, Some(vec!["101".to_string()]));
}

#[test]
fn dropping_duplicates_is_found() {
    let sort = "(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) \
        ((Cons y r) (if (< x y) (Cons x xs) (if (eq x y) xs (Cons y (insert x r))))))))
        (def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
        (spec sort : (-> (List Int) (List Int)) (prop keeps-length (fn (xs) (eq (length (sort xs)) (length xs)))))";
    let mut c = cb(sort);
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].status, Status::Failed);
    let ce = &r[0].counterexample.as_ref().unwrap()[0];
    assert_eq!(ce.matches("Cons").count(), 2, "{ce}");
}

#[test]
fn unimplemented_mismatched_and_faulting() {
    let mut c = cb(REV_SPEC);
    assert_eq!(
        run(&mut c, Scope::Touched(vec!["rev".into()]))[0].status,
        Status::Unimplemented
    );
    c.define("(def rev : (-> (List Int) (List Int)) (fn (xs) xs))")
        .unwrap();
    let r = run(&mut c, Scope::Touched(vec!["rev".into()]));
    assert_eq!(r[0].status, Status::TypeMismatch);
    c.define(
        "(def spin (fn (n) (spin n)))\n(law loops (fn (n) (the Bool (spin n))))\n\
         (law boom (fn (n) (the Bool (panic \"no\"))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Stale);
    let by = |n: &str| r.iter().find(|r| r.property == n).unwrap();
    assert_eq!(by("loops").status, Status::BudgetExceeded);
    assert!(
        by("loops")
            .fault
            .as_deref()
            .unwrap()
            .starts_with("eval.budget_exceeded")
    );
    assert_eq!(by("boom").status, Status::Failed);
    assert!(
        by("boom")
            .fault
            .as_deref()
            .unwrap()
            .starts_with("eval.panic")
    );
}

#[test]
fn out_of_time_is_unchecked_and_not_cached() {
    let mut c = cb("(law t (fn (n) (eq n n)))");
    let cfg = CheckConfig {
        time: Duration::ZERO,
        ..generous()
    };
    let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert_eq!(r[0].status, Status::Unchecked);
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
}

#[test]
fn named_checks_and_seeds() {
    let mut c = cb("(law t (fn (n) (eq n n)))\n(law u (fn () true))");
    let r = check(&mut c, &Scope::Named("u".into()), &generous()).unwrap();
    assert_eq!((r.len(), r[0].trials), (1, 1));
    let cfg = CheckConfig {
        seed: Seed::Fixed(5),
        trials: 300,
        ..generous()
    };
    let r = check(&mut c, &Scope::Named("t".into()), &cfg).unwrap();
    assert_eq!((r[0].seed, r[0].trials), (5, 300));
    let e = check(&mut c, &Scope::Named("nope".into()), &generous()).unwrap_err();
    assert_eq!(e.code, "store.not_found");
}

#[test]
fn a_target_in_stored_todo_is_not_checked() {
    let mut c = cb("(def rev (fn (xs) (append (rev-ref xs) (Nil))))\n\
         (spec rev : (forall (a) (-> (List a) (List a))) \
         (prop same-length (fn (xs) (eq (length (rev xs)) (length xs)))))");
    // `rev-ref` now returns an Int, so `rev` no longer checks and goes to todo.
    let u = c.update("rev-ref", "(def rev-ref (fn (xs) 0))").unwrap();
    assert!(u.todo.iter().any(|t| t.name == "rev"), "{:?}", u.todo);
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].status, Status::Unchecked);
    assert_eq!(r[0].fault.as_deref(), Some("it needs work first; see todo"));
    // Nothing was recorded: it is still stale.
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Unchecked);
}

const SPIN: &str = "(def spin (fn (n) (spin n)))";

#[test]
fn shrinking_never_moves_into_a_hang() {
    let mut c = cb(&format!(
        "{SPIN}\n(law p (fn (n) (if (< n 50) (the Bool (spin n)) false)))"
    ));
    let cfg = CheckConfig {
        trial: Config {
            max_steps: 50_000,
            ..generous().trial
        },
        time: Duration::from_secs(30),
        ..generous()
    };
    // Generation starts at `0`, which really does hang; a remembered `200` runs first instead,
    // so the failure found is `false`, and shrinking it passes through hanging candidates.
    let p = c.props().unwrap().remove(0);
    c.remember_counterexample(p.member, &args_json(&[Val::Int(200)]))
        .unwrap();
    let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert_eq!((r[0].status, r[0].trials), (Status::Failed, 0), "{r:?}");
    assert_eq!(r[0].counterexample, Some(vec!["50".to_string()]));
}

#[test]
fn a_false_failure_never_shrinks_into_a_fault() {
    let mut c =
        cb("(law p (fn (n) (if (< n 50) (if (< n 1) true (the Bool (panic \"x\"))) false)))");
    // As above: `0` passes, so a remembered `200` makes the first failure `false`.
    let p = c.props().unwrap().remove(0);
    c.remember_counterexample(p.member, &args_json(&[Val::Int(200)]))
        .unwrap();
    let r = run(&mut c, Scope::Stale);
    assert_eq!((r[0].status, r[0].trials), (Status::Failed, 0), "{r:?}");
    assert_eq!(r[0].counterexample, Some(vec!["50".to_string()]));
    assert_eq!(r[0].fault, None);
}

/// Counts down from `k`: about `k` iterations, then `false`.
const COUNT: &str = "(def count (fn (k) (if (< k 1) false (count (- k 1)))))";
const SLOW_STEPS: u32 = 30_000;

#[test]
fn the_deadline_never_turns_into_a_cached_budget_failure() {
    // Calibrate one trial of the slow loop.
    let mut c = cb(&format!(
        "{COUNT}\n(law fast (fn (n) (eq (count {SLOW_STEPS}) false)))"
    ));
    let t0 = Instant::now();
    let cfg1 = CheckConfig {
        trials: 1,
        ..generous()
    };
    assert_eq!(
        check(&mut c, &Scope::Stale, &cfg1).unwrap()[0].status,
        Status::Passed
    );
    let one = t0.elapsed();
    for factor in [1.1, 1.5, 2.0, 3.0, 5.0] {
        let mut c = cb(&format!(
            "{COUNT}\n(law slow (fn (n) (count {SLOW_STEPS})))"
        ));
        let cfg = CheckConfig {
            time: one.mul_f64(factor),
            ..generous()
        };
        let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
        assert_ne!(r[0].status, Status::BudgetExceeded, "x{factor}: {r:?}");
        let r = run(&mut c, Scope::All);
        assert_ne!(r[0].status, Status::BudgetExceeded, "x{factor}: {r:?}");
        assert_eq!(r[0].status, Status::Failed, "x{factor}: {r:?}");
    }
}

#[test]
fn more_trials_rerun_a_passed_property() {
    let mut c = cb("(law t (fn (n) (eq n n)))");
    let cfg = CheckConfig {
        trials: 10,
        ..generous()
    };
    let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert_eq!((r[0].status, r[0].trials), (Status::Passed, 10));
    let r = run(&mut c, Scope::Stale);
    assert_eq!((r[0].status, r[0].trials), (Status::Passed, 100));
}

#[test]
fn cached_reads_without_running() {
    let mut c = cb(&format!("(def rev (fn (xs) (rev-ref xs)))\n{REV_SPEC}"));
    let r = cached(&c, "rev").unwrap();
    assert_eq!(
        (r.len(), r[0].property.as_str(), r[0].status),
        (1, "rev/matches", Status::Unchecked)
    );
    // Reading ran nothing: the property is still stale.
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
    let r = cached(&c, "rev").unwrap();
    assert_eq!((r[0].status, r[0].trials), (Status::Passed, 100));
}

#[test]
fn a_random_seed_always_reruns() {
    let mut c = cb("(law t (fn (n) (eq n n)))");
    run(&mut c, Scope::Stale);
    let cfg = CheckConfig {
        seed: Seed::Random,
        ..generous()
    };
    let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert_eq!((r.len(), r[0].status), (1, Status::Passed));
}

#[test]
fn calling_exit_is_refused_and_never_runs() {
    // `exit` is `io`, so a property may not call it (spec.effectful_property).
    let mut c = cb("");
    let ds = c
        .define("(law x (fn (n) (the Bool (exit 3))))")
        .expect_err("refused");
    assert_eq!(ds[0].code, "spec.effectful_property");
    // Through an implementation, it is reported without running.
    c.define(
        "(spec quit : (-> Int Bool) (prop p (fn (n) (quit n))))\n\
         (def quit (fn (n) (the Bool (exit n))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Named("quit".into()));
    assert_eq!((r[0].status, r[0].trials), (Status::Effectful, 0), "{r:?}");
}

#[test]
fn a_remembered_counterexample_of_the_wrong_arity_is_ignored() {
    let mut c = cb("(law t (fn (n) (eq n n)))");
    let p = c.props().unwrap().remove(0);
    c.remember_counterexample(p.member, &args_json(&[Val::Int(1), Val::Int(2)]))
        .unwrap();
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].status, Status::Passed);
    assert!(r[0].trials > 0);
}

#[test]
fn verdicts_that_need_no_run_ignore_the_deadline() {
    let mut c = cb(REV_SPEC);
    let cfg = CheckConfig {
        time: Duration::ZERO,
        ..generous()
    };
    assert_eq!(
        check(&mut c, &Scope::Touched(vec!["rev".into()]), &cfg).unwrap()[0].status,
        Status::Unimplemented
    );
}

const ID_PROP: &str = "(prop same (fn (n) (eq (f n) n)))";

#[test]
fn generalising_a_spec_type_is_not_a_cached_mismatch() {
    let mut c = cb(&format!(
        "(def f : (-> Int Int) (fn (n) n))\n(spec f : (forall (a) (-> a a)) {ID_PROP})"
    ));
    assert_eq!(
        run(&mut c, Scope::Touched(vec!["f".into()]))[0].status,
        Status::TypeMismatch
    );
    c.update("f", &format!("(spec f : (-> Int Int) {ID_PROP})"))
        .unwrap();
    assert_eq!(run(&mut c, Scope::All)[0].status, Status::Passed);
    assert_eq!(cached(&c, "f").unwrap()[0].status, Status::Passed);
}

#[test]
fn generalising_a_spec_type_is_not_a_cached_pass() {
    let mut c = cb(&format!(
        "(def f : (-> Int Int) (fn (n) n))\n(spec f : (-> Int Int) {ID_PROP})"
    ));
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
    c.update("f", &format!("(spec f : (forall (a) (-> a a)) {ID_PROP})"))
        .unwrap();
    assert_eq!(run(&mut c, Scope::All)[0].status, Status::TypeMismatch);
    assert_eq!(cached(&c, "f").unwrap()[0].status, Status::TypeMismatch);
}

#[test]
fn reverting_to_a_known_bad_version_reports_the_failure() {
    let mut c = cb(&format!("(def rev (fn (xs) xs))\n{REV_SPEC}"));
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Failed);
    c.update("rev", "(def rev (fn (xs) (rev-ref xs)))").unwrap();
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
    c.update("rev", "(def rev (fn (xs) xs))").unwrap();
    // Stale omits the cached failure; Touched reports it.
    assert!(run(&mut c, Scope::Stale).is_empty());
    let r = run(&mut c, Scope::Touched(vec!["rev".into()]));
    assert_eq!(
        (r.len(), r[0].property.as_str(), r[0].status),
        (1, "rev/matches", Status::Failed)
    );
    // By the property's own name too; an untouched name reports nothing cached.
    let r = run(&mut c, Scope::Touched(vec!["rev/matches".into()]));
    assert_eq!(r[0].status, Status::Failed);
    assert!(run(&mut c, Scope::Touched(vec!["other".into()])).is_empty());
}

#[test]
fn an_example_is_fully_checked_after_one_run() {
    let mut c = cb("(law ex (fn () true))\n(law unit-ex (fn (u) (eq u unit)))");
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r.len(), 2, "{r:?}");
    assert!(
        r.iter()
            .all(|r| r.status == Status::Passed && r.trials == 1),
        "{r:?}"
    );
    // Not re-run: neither scope reports a cached example as new work.
    assert!(run(&mut c, Scope::Stale).is_empty());
    let touched = run(&mut c, Scope::Touched(vec!["other".into()]));
    assert!(touched.is_empty(), "{touched:?}");
    // Reported (from the cache) where asked for.
    let r = run(&mut c, Scope::Touched(vec!["ex".into()]));
    assert_eq!((r.len(), r[0].trials), (1, 1));
}

/// A regression guard: resolving a spec's implementation once per property made a cached check
/// of one large spec quadratic (seconds for a few hundred properties).
#[test]
fn a_large_spec_is_checked_from_the_cache() {
    let mut src =
        String::from("(def id (fn (xs) xs)) (spec id : (forall (a) (-> (List a) (List a)))");
    for i in 0..200 {
        src.push_str(&format!(" (prop p{i} (fn (xs) (eq (id xs) xs)))"));
    }
    src.push(')');
    let mut c = cb(&src);
    let cfg = CheckConfig {
        trials: 1,
        ..generous()
    };
    let first = check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(first.len(), 200);
    assert!(
        first.iter().all(|r| r.status == Status::Passed),
        "{first:?}"
    );
    let again = check(&mut c, &Scope::Named("id".into()), &cfg).unwrap();
    assert_eq!(again, first);
    assert_eq!(cached(&c, "id").unwrap(), first);
}

#[test]
fn unimplemented_and_mismatched_are_reported_only_where_touched() {
    let mut c = cb(REV_SPEC);
    assert!(run(&mut c, Scope::Stale).is_empty());
    assert!(run(&mut c, Scope::Touched(vec!["other".into()])).is_empty());
    let r = run(&mut c, Scope::Touched(vec!["rev".into()]));
    assert_eq!(r[0].status, Status::Unimplemented);
    let r = run(&mut c, Scope::Touched(vec!["rev/matches".into()]));
    assert_eq!(r[0].status, Status::Unimplemented);
    assert_eq!(run(&mut c, Scope::All)[0].status, Status::Unimplemented);
    c.define("(def rev : (-> (List Int) (List Int)) (fn (xs) xs))")
        .unwrap();
    assert!(run(&mut c, Scope::Stale).is_empty());
    assert!(run(&mut c, Scope::Touched(vec!["other".into()])).is_empty());
    let r = run(&mut c, Scope::Touched(vec!["rev".into()]));
    assert_eq!(r[0].status, Status::TypeMismatch);
    let r = run(&mut c, Scope::Named("rev".into()));
    assert_eq!(r[0].status, Status::TypeMismatch);
    // todo lists both kinds regardless.
    assert!(c.todo().unwrap().iter().any(|t| t.name == "rev"));
}

#[test]
fn a_law_over_a_non_regular_type_is_checked() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut c = cb("(data (Pair2 a b) (MkPair2 a b))\n\
             (data (P a) (PL a) (PN (P (Pair2 a a))))\n\
             (law l (fn (x) (the Bool (eq x (the (P Int) x)))))");
        let r = run(&mut c, Scope::Stale);
        let _ = tx.send(
            r.iter()
                .map(|r| (r.property.clone(), r.status, r.trials))
                .collect::<Vec<_>>(),
        );
    });
    let r = rx
        .recv_timeout(Duration::from_secs(60))
        .expect("checking did not finish in time");
    assert_eq!(r, [("l".to_string(), Status::Passed, 100)]);
}

#[test]
fn a_failing_law_over_a_non_regular_type_shrinks() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut c = cb("(data (Pair2 a b) (MkPair2 a b))\n\
             (data (P a) (PL a) (PN (P (Pair2 a a))))\n\
             (law shallow (fn (x) (match (the (P Int) x) ((PL _) true) ((PN _) false))))");
        let r = run(&mut c, Scope::Stale);
        let _ = tx.send((r[0].status, r[0].counterexample.clone()));
    });
    let (status, ce) = rx
        .recv_timeout(Duration::from_secs(60))
        .expect("checking did not finish in time");
    assert_eq!(status, Status::Failed);
    assert_eq!(ce.unwrap(), ["(PN (PL (MkPair2 0 0)))"]);
}

#[test]
fn properties_over_a_namespaced_type_are_checked() {
    let mut c = cb("(data geo.Shape (geo.Circle Int) (geo.Square Int))
(def flip : (-> geo.Shape geo.Shape) (fn (s) (match s ((geo.Circle n) (geo.Square n)) ((geo.Square n) (geo.Circle n)))))
(spec flip : (-> geo.Shape geo.Shape) (prop involutive (fn (s) (eq (flip (flip s)) s))))");
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].status, Status::Passed, "{:?}", r[0]);
}

/// A mounted library's properties are its own: `define`'s checks (`Stale`, `Touched`) and a
/// check of everything (`All`) leave them out, so a big library (std) neither floods the output
/// nor eats the time budget of the user's properties. `Named` still checks them.
#[test]
fn library_properties_run_only_when_named() {
    let mut lib = Codebase::open_in_memory().unwrap();
    lib.define(
        "(namespace m)
(def one 1)
(spec one : Int (prop is-one (fn () (eq one 1))))",
    )
    .unwrap();
    let b = lib.pack("m", Some("m"), Some("1.0.0")).unwrap();
    let mut c = cb(&format!("(def rev (fn (xs) (rev-ref xs)))\n{REV_SPEC}"));
    c.install(&b, None, "test").unwrap();
    let names = |rs: Vec<alang_check::CheckResult>| -> Vec<String> {
        rs.into_iter().map(|r| r.property).collect()
    };
    assert_eq!(names(run(&mut c, Scope::Stale)), ["rev/matches"]);
    assert_eq!(
        names(run(&mut c, Scope::Touched(vec!["rev".into()]))),
        ["rev/matches"]
    );
    assert_eq!(names(run(&mut c, Scope::All)), ["rev/matches"]);
    let r = run(&mut c, Scope::Named("lib.m.one".into()));
    assert_eq!(
        (r[0].property.as_str(), r[0].status),
        ("lib.m.one/is-one", Status::Passed)
    );
}

/// A spec's properties run the implementation with a row variable given bare to a data type's
/// row parameter (`e` in `(Resp e)`, H10) at the empty row, as a row's tail is: directly
/// (`code`, `mk`) and nested in another type's argument (`(L (Resp e))`), in a parameter and in
/// a result. alang-store's `a_spec_with_a_bare_row_argument_is_tested_at_the_empty_row` checks
/// the same specs are accepted; this one runs them.
#[test]
fn a_spec_with_a_bare_row_argument_runs_at_the_empty_row() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(data (Body e) (Full Int) (Chunks (-> Unit (! [exn | e] Int))))
(data (Resp e) (Resp Int (Body e)))
(data (L a) (N) (C a (L a)))",
    )
    .unwrap();
    c.define(
        "(spec code : (forall (e) (-> (Resp e) (! [] Int))) (prop full (fn (n) (eq (code (Resp n (Full 1))) n))))
(def code : (forall (e) (-> (Resp e) (! [] Int))) (fn (r) (match r ((Resp c _) c))))
(spec mk : (forall (e) (-> Int (! [] (Resp e)))) (prop status (fn (n) (eq (code (mk n)) n))))
(def mk : (forall (e) (-> Int (! [] (Resp e)))) (fn (c) (Resp c (Full 0))))
(spec codes : (forall (e) (-> (L (Resp e)) (! [] (L Int)))) (prop one (fn (n) (eq (codes (C (Resp n (Full 1)) (N))) (C n (N))))))
(def codes : (forall (e) (-> (L (Resp e)) (! [] (L Int)))) (fn (rs) (match rs ((N) (N)) ((C r more) (C (code r) (codes more))))))
(spec mks : (forall (e) (-> Int (! [] (L (Resp e))))) (prop one (fn (n) (eq (codes (mks n)) (C n (N))))))
(def mks : (forall (e) (-> Int (! [] (L (Resp e))))) (fn (c) (C (mk c) (N))))",
    )
    .unwrap();
    let mut got: Vec<(String, Status)> = run(&mut c, Scope::All)
        .into_iter()
        .map(|r| (r.property, r.status))
        .collect();
    got.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(
        got,
        [
            ("code/full".to_string(), Status::Passed),
            ("codes/one".to_string(), Status::Passed),
            ("mk/status".to_string(), Status::Passed),
            ("mks/one".to_string(), Status::Passed),
        ]
    );
}
