use alang_store::*;

const DOWN: &str = "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
                    (def use (fn (n) (+ 1 (down n))))";

fn ty(c: &Codebase, name: &str) -> String {
    c.ls(name)
        .unwrap()
        .into_iter()
        .find(|i| i.name == name)
        .unwrap()
        .type_text
}

fn with_down() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(DOWN).unwrap();
    c
}

#[test]
fn assume_total_removes_div_at_once_and_from_dependents() {
    let mut c = with_down();
    assert_eq!(ty(&c, "down"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
    c.define("(assume-total down)").unwrap();
    assert_eq!(ty(&c, "down"), "(-> Int Int)");
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
}

#[test]
fn an_unknown_name_is_refused() {
    let mut c = with_down();
    let e = c.define("(assume-total nope)").unwrap_err();
    assert_eq!(e[0].code, "effect.assume_unknown");
}

#[test]
fn a_changed_term_makes_its_assumption_stale_until_reaffirmed() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    let up = c
        .update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    let t = up
        .todo
        .iter()
        .find(|t| t.kind == Kind::Assumption && t.name == "down")
        .expect("the assumption is in todo");
    assert!(
        t.reason.starts_with("effect.assumption_stale"),
        "{}",
        t.reason
    );
    assert_eq!(ty(&c, "down"), "(-> Int (! [div] Int))");
    assert!(c.assumptions().unwrap()[0].stale);
    c.define("(assume-total down)").unwrap();
    assert!(!c.assumptions().unwrap()[0].stale);
    assert_eq!(ty(&c, "down"), "(-> Int Int)");
    assert!(c.todo().unwrap().iter().all(|t| t.kind != Kind::Assumption));
}

#[test]
fn assumptions_are_listed_with_their_lock_state() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    let a = c.assumptions().unwrap();
    assert_eq!(a.len(), 1);
    assert_eq!(
        (a[0].name.as_str(), a[0].stale, a[0].lock),
        ("down", false, None)
    );
    let locked = c.lock("down").unwrap();
    assert!(locked.iter().any(|l| l.kind == Kind::Assumption));
    assert_eq!(c.assumptions().unwrap()[0].lock, Some(LockState::Locked));
}

#[test]
fn a_locked_assumption_cannot_be_removed_but_can_be_reaffirmed() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.lock("down").unwrap();
    assert_eq!(c.unassume("down").unwrap_err()[0].code, "spec.locked");
    c.update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    c.define("(assume-total down)").unwrap();
    assert_eq!(
        c.lock_state(Kind::Assumption, "down").unwrap(),
        Some(LockState::Drifted)
    );
}

#[test]
fn unassume_puts_div_back() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.unassume("down").unwrap();
    assert_eq!(ty(&c, "down"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
    assert!(c.assumptions().unwrap().is_empty());
}

#[test]
fn an_assumption_in_a_namespace_resolves_its_term() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(namespace geo)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))")
        .unwrap();
    c.define("(namespace geo)\n(assume-total down)").unwrap();
    assert_eq!(c.assumptions().unwrap()[0].name, "geo.down");
    assert_eq!(ty(&c, "geo.down"), "(-> Int Int)");
}

#[test]
fn reverting_the_term_clears_the_stale_todo_and_the_claim_applies_again() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
    let up = c
        .update("down", "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))")
        .unwrap();
    assert!(up.todo.iter().all(|t| t.kind != Kind::Assumption), "{up:?}");
    assert!(c.todo().unwrap().iter().all(|t| t.kind != Kind::Assumption));
    assert!(!c.assumptions().unwrap()[0].stale);
    assert_eq!(ty(&c, "down"), "(-> Int Int)");
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
}

#[test]
fn update_reaffirms_and_needs_an_existing_assumption() {
    let mut c = with_down();
    let e = c.update("down", "(assume-total down)").unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
    c.define("(assume-total down)").unwrap();
    c.update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    assert!(c.assumptions().unwrap()[0].stale);
    c.update("down", "(assume-total down)").unwrap();
    assert!(!c.assumptions().unwrap()[0].stale);
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
}

#[test]
fn an_assumed_caf_does_not_diverge_when_evaluated() {
    let mut c = with_down();
    c.define("(def five (down 5))\n(def six (fn (u) (+ 1 five)))")
        .unwrap();
    assert_eq!(ty(&c, "six"), "(forall (a) (-> a (! [div] Int)))");
    c.define("(assume-total five)").unwrap();
    assert_eq!(ty(&c, "six"), "(forall (a) (-> a Int))");
}

#[test]
fn unassume_of_a_stale_assumption_rechecks_from_its_target() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    assert!(c.assumptions().unwrap()[0].stale);
    c.unassume("down").unwrap();
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
    assert!(c.assumptions().unwrap().is_empty());
}

#[test]
fn unassume_after_a_rename_puts_div_back_on_the_users() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.rename(Kind::Term, "down", "down2").unwrap();
    c.unassume("down").unwrap();
    assert_eq!(ty(&c, "down2"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
}

#[test]
fn define_with_its_assumption_reports_the_assumed_type() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = c.define(&format!("{DOWN}\n(assume-total down)")).unwrap();
    let down = d
        .items
        .iter()
        .find(|i| i.kind == Kind::Term && i.name == "down")
        .unwrap();
    assert_eq!(down.type_text, "(-> Int Int)");
    let u = d.items.iter().find(|i| i.name == "use").unwrap();
    assert_eq!(u.type_text, ty(&c, "use"));
}
