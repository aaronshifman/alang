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
}
