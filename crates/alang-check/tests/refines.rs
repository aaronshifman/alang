use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, Scope, Status, check};
use alang_interp::Config;
use alang_store::{Codebase, Kind};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (< y x) (Cons y (fins x r)) (Cons x xs))))))
(def fsort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (fins x (fsort r))))))
(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag (fsort xs))))))
(def any? (fn (b) true))
(def rare? (fn (b) (match b ((Bag xs) (eq (len xs) 17)))))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c.define(extra).unwrap();
    c
}

/// Generous deadlines, so a slow machine never turns a verdict into `Unchecked`.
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
fn a_correct_implementation_agrees_and_is_cached() {
    let mut c = cb("(refines agree fsort isort)");
    let r = run(&mut c, Scope::Stale);
    assert_eq!(
        (r[0].property.as_str(), r[0].status),
        ("agree", Status::Passed)
    );
    assert!(run(&mut c, Scope::Stale).is_empty(), "cached");
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_wrong_implementation_fails_with_a_shrunk_counterexample() {
    let mut c = cb("(def bad (fn (xs) xs))\n(refines bad-agrees bad isort)");
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].status, Status::Failed);
    let ce = &r[0].counterexample.as_ref().unwrap()[0];
    assert_eq!(ce.matches("Cons").count(), 2, "{ce}");
    assert_eq!(c.todo().unwrap()[0].reason, "spec.failed: bad-agrees");
}

#[test]
fn via_compares_through_the_abstraction() {
    let mut c = cb("(refines bagged bag-sort isort via unbag)");
    assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
}

#[test]
fn when_discards_and_a_rare_invariant_is_vacuous() {
    let mut c = cb("(refines all bag-sort isort via unbag when any?)\n\
                    (refines few bag-sort isort via unbag when rare?)");
    let rs = run(&mut c, Scope::Stale);
    let all = rs.iter().find(|r| r.property == "all").unwrap();
    assert_eq!(all.discarded, Some(0), "{all:?}");
    assert!(all.warnings.is_empty(), "{all:?}");
    let few = rs.iter().find(|r| r.property == "few").unwrap();
    assert_eq!(few.status, Status::Passed, "{few:?}");
    assert!(few.discarded.unwrap() > 0, "{few:?}");
    assert!(
        few.warnings.iter().any(|w| w.code == "check.vacuous"),
        "{few:?}"
    );
}

#[test]
fn updating_f_m_abs_or_inv_rechecks_the_law() {
    for (name, src) in [
        // Replacements keep their types: a polymorphic F or M would unify directly at the argument,
        // leave no mapped argument, and send the law to todo (`when` with nothing to apply to).
        (
            "bag-sort",
            "(def bag-sort (fn (b) (match b ((Bag xs) (Bag xs)))))",
        ),
        ("isort", "(def isort (fn (xs) (the (List Int) xs)))"),
        ("unbag", "(def unbag (fn (b) (Nil)))"),
        ("any?", "(def any? (fn (b) false))"),
    ] {
        let mut c = cb("(refines all bag-sort isort via unbag when any?)");
        assert_eq!(run(&mut c, Scope::Stale)[0].status, Status::Passed);
        let u = c.update(name, src).unwrap();
        assert!(
            u.moved
                .iter()
                .any(|m| m.kind == Kind::Law && m.name == "all"),
            "{name}: {u:?}"
        );
        assert_eq!(run(&mut c, Scope::Stale).len(), 1, "{name}: re-checked");
    }
}

#[test]
fn renaming_f_rewrites_the_law() {
    let mut c = cb("(refines agree fsort isort)");
    c.rename(Kind::Term, "fsort", "quick-sort").unwrap();
    assert_eq!(
        c.view("agree").unwrap().source,
        "(refines agree quick-sort isort)"
    );
    assert!(
        run(&mut c, Scope::All)
            .iter()
            .all(|r| r.status == Status::Passed)
    );
}

#[test]
fn a_locked_refines_cannot_be_changed() {
    let mut c = cb("(refines agree fsort isort)");
    c.lock("agree").unwrap();
    let ds = c
        .update("agree", "(refines agree isort isort)")
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    assert_eq!(
        c.view("agree").unwrap().source,
        "(refines agree fsort isort)"
    );
}

#[test]
fn adequacy_mutates_the_target() {
    let mut c = cb("(refines agree fsort isort)");
    let cfg = AdequacyConfig {
        check: generous(),
        time: Duration::from_secs(120),
        ..AdequacyConfig::default()
    };
    assert_eq!(
        adequacy(&mut c, "agree", None, &cfg).unwrap_err().code,
        "check.no_target"
    );
    let a = adequacy(&mut c, "agree", Some("fsort"), &cfg).unwrap();
    assert_eq!(a.subject, "fsort");
    assert!(a.killed > 0, "{a:#?}");
}
