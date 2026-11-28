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
fn a_name_without_a_spec_says_so() {
    let mut c = cb();
    for e in [c.lock("ok?").unwrap_err(), c.unlock("ok?").unwrap_err()] {
        assert_eq!(e.code, "store.not_found");
        assert_eq!(
            e.message, "`ok?` has no spec, law or assumption to lock",
            "{e:?}"
        );
        assert!(!e.message.contains("nothing is named"), "{e:?}");
    }
    let e = c.lock("List").unwrap_err();
    assert_eq!(
        e.message, "`List` has no spec, law or assumption to lock",
        "{e:?}"
    );
    let e = c.lock("nope").unwrap_err();
    assert!(e.message.contains("nothing is named `nope`"), "{e:?}");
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

/// A lock pins a human's intent to a name: renaming its definition would carry the lock off
/// that name, which could then be defined again without it (review R2).
#[test]
fn renaming_a_definition_with_locked_properties_is_refused() {
    let mut c = cb();
    c.lock("id").unwrap();
    let before = c.locks().unwrap();
    let ds = c.rename(Kind::Term, "id", "same").unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(
        ds[0].message.contains("`id/ok`") && ds[0].message.contains("`id/same`"),
        "{}",
        ds[0].message
    );
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("alang unlock") && hint.contains("alongside"),
        "{hint}"
    );
    // Nothing moved: the lock still names `id`, and `same` is not bound.
    assert_eq!(c.locks().unwrap(), before);
    assert!(c.view("id").is_ok());
    assert!(c.view("same").is_err());
    // Once a human unlocks it, the rename goes through.
    c.unlock("id").unwrap();
    c.rename(Kind::Term, "id", "same").unwrap();
    assert!(c.view("same").is_ok());
}

fn drift_todo(c: &Codebase) -> Vec<String> {
    c.todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.reason.starts_with("spec.locked_drift"))
        .map(|t| t.name)
        .collect()
}

#[test]
fn changing_a_helper_drifts_the_lock() {
    let mut c = cb();
    c.lock("id").unwrap();
    assert!(
        c.lock_view(Kind::Spec, "id/ok")
            .unwrap()
            .unwrap()
            .moved_helpers
            .is_empty()
    );
    // `id/ok` uses `ok?`, so changing `ok?` moves it.
    c.update("ok?", "(def ok? (fn (xs) false))").unwrap();
    assert_eq!(
        c.lock_state(Kind::Spec, "id/ok").unwrap(),
        Some(LockState::Drifted)
    );
    assert_eq!(
        c.lock_state(Kind::Spec, "id/same").unwrap(),
        Some(LockState::Locked)
    );
    assert_eq!(drift_todo(&c), ["id/ok"]);
    let v = c.lock_view(Kind::Spec, "id/ok").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert_eq!(v.moved_helpers, ["ok?"]);
    assert!(v.approved_source.unwrap().contains("(prop ok"));
    assert_eq!(c.lock_view(Kind::Spec, "id/extra").unwrap(), None);
    // Re-approving clears it.
    c.lock("id/ok").unwrap();
    assert!(drift_todo(&c).is_empty());
    // So does reverting the helper.
    c.update("ok?", "(def ok? (fn (xs) true))").unwrap();
    assert_eq!(drift_todo(&c), ["id/ok"]);
    c.update("ok?", "(def ok? (fn (xs) false))").unwrap();
    assert!(drift_todo(&c).is_empty());
}

#[test]
fn a_dropped_locked_property_is_reported_before_type_errors() {
    let mut c = cb();
    c.lock("id").unwrap();
    // The new spec has a type error in `same` and drops the locked `ok`.
    let before = (c.sources().unwrap(), c.locks().unwrap());
    let ds = c
        .update(
            "id",
            &format!("(spec id : {TY} (prop same (fn (xs) (nope xs))))"),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    assert_eq!(before, (c.sources().unwrap(), c.locks().unwrap()));
}

#[test]
fn locked_law_wording() {
    let mut c = cb();
    c.lock("l").unwrap();
    let ds = c.update("l", "(law l (fn (x) true))").unwrap_err();
    assert!(
        ds[0].message.contains("the law `l` is locked"),
        "{}",
        ds[0].message
    );
    c.lock("id").unwrap();
    let ds = c
        .update("id", &format!("(spec id : {TY} {SAME})"))
        .unwrap_err();
    assert!(
        ds[0].message.contains("`id` has locked properties"),
        "{}",
        ds[0].message
    );
}

#[test]
fn renaming_a_helper_keeps_locks_and_resubmission_works() {
    let mut c = cb();
    c.lock("id").unwrap();
    c.rename(Kind::Term, "ok?", "fine?").unwrap();
    c.rename(Kind::Data, "List", "Seq").unwrap();
    let ls = c.locks().unwrap();
    assert!(ls.iter().all(|l| l.state == LockState::Locked), "{ls:?}");
    // The current source is rewritten (the approved member itself is unchanged).
    let srcs = c.sources().unwrap();
    let spec = srcs.iter().find(|s| s.name == "id" && s.kind == Kind::Spec);
    let src = &spec.unwrap().source;
    assert!(src.contains("fine?") && src.contains("Seq"), "{src}");
    // So is the approved source recorded in the lock.
    let approved = c
        .lock_view(Kind::Spec, "id/ok")
        .unwrap()
        .unwrap()
        .approved_source
        .unwrap();
    assert!(
        approved.contains("fine?") && !approved.contains("ok?") && approved.contains("Seq"),
        "{approved}"
    );
    c.update(
        "id",
        "(spec id : (forall (a) (-> (Seq a) (Seq a)))
  (prop same (fn (xs) (eq (id xs) xs)))
  (prop ok (fn (xs) (fine? (id xs)))))",
    )
    .unwrap();
    assert!(
        c.locks()
            .unwrap()
            .iter()
            .all(|l| l.state == LockState::Locked)
    );
}

fn approved(c: &Codebase, name: &str) -> String {
    c.lock_view(Kind::Spec, name)
        .unwrap()
        .unwrap()
        .approved_source
        .unwrap()
}

#[test]
fn approved_source_follows_the_type_the_spec_has_when_locked() {
    let mut c = cb();
    c.update(
        "id",
        &format!("(spec id : (-> (List Int) (List Int)) {SAME} {OK})"),
    )
    .unwrap();
    c.lock("id").unwrap();
    let src = approved(&c, "id/same");
    assert!(
        src.contains("(List Int)") && !src.contains("forall"),
        "{src}"
    );
}

#[test]
fn approved_source_names_its_own_spec_not_one_with_the_same_body() {
    let mut c = cb();
    c.define("(def id2 (fn (xs) xs))").unwrap();
    c.define(&format!("(spec id2 : {TY} {SAME})")).unwrap();
    c.lock("id").unwrap();
    let src = approved(&c, "id/same");
    assert!(src.contains("(spec id "), "{src}");
}

#[test]
fn moved_helpers_use_current_names() {
    let mut c = cb();
    c.lock("id").unwrap();
    c.rename(Kind::Term, "ok?", "fine?").unwrap();
    assert_eq!(
        c.lock_state(Kind::Spec, "id/ok").unwrap(),
        Some(LockState::Locked)
    );
    // An unrelated helper that ends up with the same body (hence the same member).
    c.define("(def no? (fn (xs) false))").unwrap();
    c.update("fine?", "(def fine? (fn (xs) false))").unwrap();
    let v = c.lock_view(Kind::Spec, "id/ok").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert_eq!(v.moved_helpers, ["fine?"]);
}

#[test]
fn a_law_drifts_too() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def ok? (fn (x) true))\n(law l (fn (x) (ok? x)))")
        .unwrap();
    c.lock("l").unwrap();
    c.update("ok?", "(def ok? (fn (x) false))").unwrap();
    let t: Vec<_> = c
        .todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.reason.starts_with("spec.locked_drift"))
        .collect();
    assert_eq!(t.len(), 1);
    assert_eq!((t[0].kind, t[0].name.as_str()), (Kind::Law, "l"));
    let v = c.lock_view(Kind::Law, "l").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert_eq!(v.moved_helpers, ["ok?"]);
}

#[test]
fn a_row_already_in_todo_has_no_second_drift_entry() {
    let mut c = cb();
    c.lock("id").unwrap();
    // The row drifts first, then a type-breaking helper sends it to the stored todo; it must not
    // also get a drift entry.
    c.update("ok?", "(def ok? (fn (xs) false))").unwrap();
    c.update("ok?", "(def ok? (fn (xs) 1))").unwrap();
    let ts: Vec<_> = c
        .todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.name == "id/ok")
        .collect();
    assert_eq!(ts.len(), 1);
    assert!(
        ts[0].reason.starts_with("type.mismatch"),
        "{}",
        ts[0].reason
    );
}

#[test]
fn restoring_locks() {
    let mut c = cb();
    let at = c.lock("l").unwrap()[0].at;
    let mut d = cb();
    d.restore_lock(
        Kind::Law,
        "l",
        at,
        "2026-01-01T00:00:00Z",
        "old\nsource \"q\"",
    )
    .unwrap();
    assert_eq!(
        d.lock_state(Kind::Law, "l").unwrap(),
        Some(LockState::Locked)
    );
    assert_eq!(
        d.lock_view(Kind::Law, "l")
            .unwrap()
            .unwrap()
            .approved_source
            .as_deref(),
        Some("old\nsource \"q\"")
    );
    let other = c.lock("id/ok").unwrap()[0].at;
    d.restore_lock(Kind::Law, "l", other, "2026-01-01T00:00:00Z", "x")
        .unwrap();
    assert_eq!(
        d.lock_state(Kind::Law, "l").unwrap(),
        Some(LockState::Drifted)
    );
    assert_eq!(
        d.restore_lock(Kind::Law, "gone", at, "2026-01-01T00:00:00Z", "x")
            .unwrap_err()
            .code,
        "import.unknown_lock"
    );
}

#[test]
fn a_lock_restored_at_an_absent_member_has_unknown_helpers() {
    let mut c = cb();
    let mut at = c.lock("l").unwrap()[0].at;
    at.hash.0[0] ^= 0xff;
    c.restore_lock(Kind::Law, "l", at, "2026-01-01T00:00:00Z", "(law l ...)")
        .unwrap();
    let v = c.lock_view(Kind::Law, "l").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert!(v.helpers_unknown);
    assert!(v.moved_helpers.is_empty());
    // An ordinary lock knows its helpers.
    c.lock("id").unwrap();
    assert!(
        !c.lock_view(Kind::Spec, "id/ok")
            .unwrap()
            .unwrap()
            .helpers_unknown
    );
}

/// Drift and lock refusal compare stored (fully qualified) forms, so short names under a
/// `(namespace …)` header neither hide a helper nor make an unchanged row look changed.
#[test]
fn namespaced_locks_compare_full_names() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("(namespace geo)\n{BASE}")).unwrap();
    c.lock("geo.id").unwrap();
    let spec = "(spec id : (forall (a) (-> (List a) (List a)))
  (prop same (fn (xs) (eq (id xs) xs)))
  (prop ok (fn (xs) (ok? (id xs)))))";
    // Unchanged, written under a header or in full.
    c.update("geo.id", &format!("(namespace geo)\n{spec}"))
        .unwrap();
    c.update("geo.id", spec).unwrap();
    c.update(
        "geo.id",
        "(spec geo.id : (forall (a) (-> (geo.List a) (geo.List a)))
  (prop same (fn (xs) (eq (geo.id xs) xs)))
  (prop ok (fn (xs) (geo.ok? (geo.id xs)))))",
    )
    .unwrap();
    assert!(
        c.locks()
            .unwrap()
            .iter()
            .all(|l| l.state == LockState::Locked)
    );
    // A real change is still refused.
    let ds = c
        .update(
            "geo.id",
            "(namespace geo)\n(spec id : (forall (a) (-> (List a) (List a))) (prop same (fn (xs) true)) (prop ok (fn (xs) (ok? (id xs)))))",
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
    // An alias with the same body: the helper the row mentions is named, in full.
    c.define("(namespace geo)\n(def no? (fn (xs) false))")
        .unwrap();
    c.update("geo.ok?", "(def ok? (fn (xs) false))").unwrap();
    let v = c.lock_view(Kind::Spec, "geo.id/ok").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert_eq!(v.moved_helpers, ["geo.ok?"]);
    assert!(
        v.approved_source.unwrap().contains("(geo.ok? (geo.id xs))"),
        "approved sources are stored in full"
    );
}
