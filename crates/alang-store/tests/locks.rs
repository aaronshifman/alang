use alang_store::{Codebase, Kind, LockState};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ok? (fn (xs) true))
(def id (fn (xs) xs))
(spec id : (forall (a) (-> (List a) (List a)))
  (prop same (fn (xs) (eq (id xs) xs)))
  (prop ok (fn (xs) (ok? (id xs)))))
(law l (fn (x) (eq x x)))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c
}

#[test]
fn locking_a_spec_locks_each_property() {
    let mut c = cb();
    let locked = c.lock("id").unwrap();
    let names: Vec<&str> = locked.iter().map(|l| l.name.as_str()).collect();
    assert_eq!(names, ["id/ok", "id/same"]);
    assert!(
        locked
            .iter()
            .all(|l| l.kind == Kind::Spec && l.state == LockState::Locked)
    );
    assert_eq!(c.lock("l").unwrap()[0].kind, Kind::Law);
    assert_eq!(c.locks().unwrap().len(), 3);
    assert_eq!(
        c.lock_state(Kind::Spec, "id/ok").unwrap(),
        Some(LockState::Locked)
    );
    assert_eq!(c.unlock("id/same").unwrap(), ["id/same"]);
    assert_eq!(c.locks().unwrap().len(), 2);
    assert_eq!(c.lock_state(Kind::Spec, "id/same").unwrap(), None);
    assert!(c.unlock("id/same").unwrap().is_empty());
    assert_eq!(c.lock("nope").unwrap_err().code, "store.not_found");
    // A definition without a spec has nothing to lock.
    assert_eq!(c.lock("ok?").unwrap_err().code, "store.not_found");
}

#[test]
fn locks_survive_reopening() {
    let dir = std::env::temp_dir().join(format!("alang-locks-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("c.db");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define(BASE).unwrap();
        c.lock("l").unwrap();
    }
    let c = Codebase::open(&path).unwrap();
    let ls = c.locks().unwrap();
    assert_eq!(ls.len(), 1);
    assert_eq!(ls[0].name, "l");
    assert!(ls[0].locked_at.ends_with('Z'), "{}", ls[0].locked_at);
    let _ = std::fs::remove_dir_all(&dir);
}

const TY: &str = "(forall (a) (-> (List a) (List a)))";
const SAME: &str = "(prop same (fn (xs) (eq (id xs) xs)))";
const OK: &str = "(prop ok (fn (xs) (ok? (id xs))))";

#[test]
fn locked_properties_cannot_change_or_go() {
    let mut c = cb();
    c.lock("id").unwrap();
    // Changing a locked property.
    let ds = c
        .update(
            "id",
            &format!("(spec id : {TY} (prop same (fn (xs) true)) {OK})"),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    assert!(ds[0].message.contains("id/same"), "{}", ds[0].message);
    // Dropping one.
    let ds = c
        .update("id", &format!("(spec id : {TY} {SAME})"))
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    assert!(ds[0].message.contains("id/ok"), "{}", ds[0].message);
    // Changing the type changes every property.
    let ds = c
        .update(
            "id",
            &format!("(spec id : (-> (List Int) (List Int)) {SAME} {OK})"),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    // Nothing changed.
    assert!(c.history("id/same").unwrap().len() == 1);
    // Adding a property, keeping the locked ones as they are, is allowed; the new one is unlocked.
    let u = c
        .update(
            "id",
            &format!("(spec id : {TY} {SAME} {OK} (prop extra (fn () true)))"),
        )
        .unwrap();
    assert!(u.moved.iter().any(|m| m.name == "id/extra"));
    assert_eq!(c.lock_state(Kind::Spec, "id/extra").unwrap(), None);
    // ...and it can be removed again.
    c.update("id", &format!("(spec id : {TY} {SAME} {OK})"))
        .unwrap();
    // Laws.
    c.lock("l").unwrap();
    assert_eq!(
        c.update("l", "(law l (fn (x) true))").unwrap_err()[0].code,
        "spec.locked"
    );
    assert_eq!(
        c.rename(Kind::Law, "l", "m").unwrap_err()[0].code,
        "spec.locked"
    );
    // The implementation stays free.
    c.update("id", "(def id (fn (xs) (Nil)))").unwrap();
}

#[test]
fn locks_follow_a_renamed_definition() {
    let mut c = cb();
    c.lock("id").unwrap();
    c.rename(Kind::Term, "id", "same").unwrap();
    let ls = c.locks().unwrap();
    let names: Vec<&str> = ls.iter().map(|l| l.name.as_str()).collect();
    assert_eq!(names, ["same/ok", "same/same"]);
    assert!(ls.iter().all(|l| l.state == LockState::Locked), "{ls:?}");
}
