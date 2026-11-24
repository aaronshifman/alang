use std::time::Duration;

use alang_check::{CheckConfig, Scope, Seed, Status, check};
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

fn run(c: &mut Codebase, scope: Scope) -> Vec<alang_check::CheckResult> {
    check(c, &scope, &CheckConfig::default()).unwrap()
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
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Unimplemented);
    c.define("(def rev : (-> (List Int) (List Int)) (fn (xs) xs))")
        .unwrap();
    let r = run(&mut c, Scope::Stale);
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
        ..CheckConfig::default()
    };
    let r = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert_eq!(r[0].status, Status::Unchecked);
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
}

#[test]
fn named_checks_and_seeds() {
    let mut c = cb("(law t (fn (n) (eq n n)))\n(law u (fn () true))");
    let r = check(&mut c, &Scope::Named("u".into()), &CheckConfig::default()).unwrap();
    assert_eq!((r.len(), r[0].trials), (1, 1));
    let cfg = CheckConfig {
        seed: Seed::Fixed(5),
        trials: 300,
        ..CheckConfig::default()
    };
    let r = check(&mut c, &Scope::Named("t".into()), &cfg).unwrap();
    assert_eq!((r[0].seed, r[0].trials), (5, 300));
    let e = check(
        &mut c,
        &Scope::Named("nope".into()),
        &CheckConfig::default(),
    )
    .unwrap_err();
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
