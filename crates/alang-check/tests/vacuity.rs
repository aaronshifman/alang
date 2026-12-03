use std::time::Duration;

use alang_check::{CheckConfig, Scope, Status, cached, check};
use alang_interp::Config;
use alang_store::Codebase;

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def id (fn (xs) xs))
(def ok? (fn (xs) true))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("{BASE}\n{extra}")).unwrap();
    c
}

/// The default config with generous deadlines, so that a slow machine never turns a verdict
/// into `Unchecked`.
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

#[test]
fn a_property_that_ignores_its_subject_warns() {
    let mut c = cb("(spec id : (forall (a) (-> (List a) (List a)))
        (prop vac (fn (xs) (eq xs xs)))
        (prop real (fn (xs) (eq (id xs) xs))))");
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    let vac = rs.iter().find(|r| r.property == "id/vac").unwrap();
    assert_eq!(vac.warnings.len(), 1, "{vac:?}");
    assert_eq!(vac.warnings[0].code, "check.vacuous");
    let real = rs.iter().find(|r| r.property == "id/real").unwrap();
    assert!(real.warnings.is_empty(), "{real:?}");
    assert_eq!(real.discarded, None);
    // Cached results carry the warning too.
    assert_eq!(cached(&c, "id/vac").unwrap()[0].warnings.len(), 1);
}

#[test]
fn a_rare_precondition_warns_and_is_counted() {
    let mut c = cb("(law rare (fn (x) (if (eq x 12345) (> x 0) true)))
        (law common (fn (x) (if (>= x 0) (eq x x) true)))");
    let rs = check(&mut c, &Scope::All, &generous()).unwrap();
    let rare = rs.iter().find(|r| r.property == "rare").unwrap();
    assert_eq!(rare.status, Status::Passed);
    assert!(rare.discarded.unwrap() >= 95, "{rare:?}");
    assert!(
        rare.warnings.iter().any(|w| w.code == "check.vacuous"),
        "{rare:?}"
    );
    let common = rs.iter().find(|r| r.property == "common").unwrap();
    assert!(common.discarded.unwrap() < 95, "{common:?}");
    assert!(common.warnings.is_empty(), "{common:?}");
    // The count is cached.
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "rare")
        .unwrap();
    assert_eq!(
        c.check_record(p.member, None).unwrap().unwrap().discarded,
        rare.discarded
    );
    assert_eq!(cached(&c, "rare").unwrap()[0].warnings.len(), 1);
}

#[test]
fn results_say_when_a_lock_drifted() {
    let mut c =
        cb("(spec id : (forall (a) (-> (List a) (List a))) (prop ok (fn (xs) (ok? (id xs)))))");
    c.lock("id").unwrap();
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    assert!(!rs[0].drifted);
    c.update("ok?", "(def ok? (fn (xs) (eq xs xs)))").unwrap();
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    assert!(rs[0].drifted, "{rs:?}");
    // Cached results say so too.
    let cs = cached(&c, "id").unwrap();
    assert!(cs[0].drifted, "{cs:?}");
}

/// The `check.vacuous` warnings of each property of `id`'s spec, by property name.
fn id_warnings(props: &str) -> Vec<(String, usize)> {
    let mut c = cb(&format!(
        "(spec id : (forall (a) (-> (List a) (List a))) {props})"
    ));
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    let mut out: Vec<(String, usize)> = rs
        .iter()
        .map(|r| {
            let n = r
                .warnings
                .iter()
                .filter(|w| w.code == "check.vacuous")
                .count();
            (r.property.clone(), n)
        })
        .collect();
    out.sort();
    out
}

#[test]
fn a_shadowed_subject_is_not_a_use() {
    let got = id_warnings(
        "(prop inner-fn (fn (xs) ((fn (id) (eq (id xs) xs)) (fn (ys) ys))))
         (prop inner-let (fn (xs) (let ((id (fn (ys) ys))) (eq (id xs) xs))))
         (prop inner-arm (fn (xs) (match xs ((Cons id _) (eq id id)) ((Nil) true))))",
    );
    assert_eq!(
        got,
        vec![
            ("id/inner-arm".into(), 1),
            ("id/inner-fn".into(), 1),
            ("id/inner-let".into(), 1),
        ]
    );
}

#[test]
fn the_subject_used_beside_a_shadowing_binder_counts() {
    let got = id_warnings(
        "(prop let-value (fn (xs) (let ((id (fn (ys) (id ys)))) (eq (id xs) xs))))
         (prop other-arm (fn (xs) (match xs ((Cons id _) (eq id id)) ((Nil) (eq (id xs) xs)))))
         (prop under-fn (fn (xs) ((fn (f) (eq (f xs) (id xs))) (fn (ys) ys))))
         (prop quoted (fn (xs) (let ((q (quote (splice (if (eq (id xs) xs) (quote true) (quote false)))))) true)))",
    );
    assert_eq!(
        got,
        vec![
            ("id/let-value".into(), 0),
            ("id/other-arm".into(), 0),
            ("id/quoted".into(), 0),
            ("id/under-fn".into(), 0),
        ]
    );
}

#[test]
fn a_negation_is_not_a_precondition() {
    let mut c = cb("(law sq (fn (x) (if (< (* x x) 0) false true)))");
    let rs = check(&mut c, &Scope::Named("sq".into()), &generous()).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:?}");
    assert_eq!(rs[0].discarded, None);
    assert!(rs[0].warnings.is_empty(), "{rs:?}");
}

#[test]
fn a_conditional_spec_property_counts_discards() {
    let mut c = cb("(spec id : (forall (a) (-> (List a) (List a)))
        (prop empty (fn (xs) (if (eq xs (Nil)) (eq (id xs) xs) true))))");
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:?}");
    let d = rs[0]
        .discarded
        .expect("a conditional property counts discards");
    assert!(d > 0 && d < rs[0].trials, "{rs:?}");
}

#[test]
fn a_precondition_under_a_let_is_found() {
    let mut c = cb("(law doubled (fn (x) (let ((y (* x 2))) (if (eq y 24690) (> y 0) true))))");
    let rs = check(&mut c, &Scope::Named("doubled".into()), &generous()).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:?}");
    assert!(rs[0].discarded.unwrap() >= 95, "{rs:?}");
    assert!(
        rs[0].warnings.iter().any(|w| w.code == "check.vacuous"),
        "{rs:?}"
    );
}

#[test]
fn a_failed_conditional_property_carries_its_discards() {
    let mut c = cb("(law small (fn (x) (if (>= x 0) (< x 5) true)))");
    let rs = check(&mut c, &Scope::Named("small".into()), &generous()).unwrap();
    assert_eq!(rs[0].status, Status::Failed, "{rs:?}");
    assert!(rs[0].discarded.is_some(), "{rs:?}");
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "small")
        .unwrap();
    assert_eq!(
        c.check_record(p.member, None).unwrap().unwrap().discarded,
        rs[0].discarded
    );
}

/// Through a letrec (LR1): the members shift the subject's index, so a property whose body
/// only calls a local function still ignores its subject, and one whose member calls the
/// subject does not.
#[test]
fn a_property_that_ignores_its_subject_through_a_letrec_warns() {
    let mut c = cb("(spec id : (forall (a) (-> (List a) (List a)))
        (prop vac (fn (xs) (letrec ((f (fn (x) (eq x x)))) (f 1))))
        (prop vac2 (fn (xs) (letrec ((f (fn (ys) (g ys))) (g (fn (ys) (eq ys ys)))) (f xs))))
        (prop real (fn (xs) (letrec ((f (fn (ys) (eq (id ys) ys)))) (f xs))))
        (prop real2 (fn (xs) (letrec ((f (fn (ys) (eq ys xs)))) (f (id xs))))))");
    let rs = check(&mut c, &Scope::Named("id".into()), &generous()).unwrap();
    for (p, vacuous) in [
        ("id/vac", true),
        ("id/vac2", true),
        ("id/real", false),
        ("id/real2", false),
    ] {
        let r = rs.iter().find(|r| r.property == p).unwrap();
        assert_eq!(r.status, Status::Passed, "{r:?}");
        let codes: Vec<&str> = r.warnings.iter().map(|w| w.code.as_str()).collect();
        if vacuous {
            assert_eq!(codes, ["check.vacuous"], "{r:?}");
        } else {
            assert!(codes.is_empty(), "{r:?}");
        }
    }
}
