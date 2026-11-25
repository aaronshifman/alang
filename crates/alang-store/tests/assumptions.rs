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
    c.unassume("down2").unwrap();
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

#[test]
fn renaming_a_term_moves_its_assumption() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.rename(Kind::Term, "down", "fall").unwrap();
    let a = c.assumptions().unwrap();
    assert_eq!(a.len(), 1);
    assert_eq!((a[0].name.as_str(), a[0].stale), ("fall", false));
    assert_eq!(ty(&c, "fall"), "(-> Int Int)");
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
    assert_eq!(
        c.stored_source(Kind::Assumption, "fall")
            .unwrap()
            .as_deref(),
        Some("(assume-total fall)")
    );
}

#[test]
fn a_locked_assumption_follows_its_terms_rename_and_stays_locked() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.lock("down").unwrap();
    c.rename(Kind::Term, "down", "fall").unwrap();
    let a = c.assumptions().unwrap();
    assert_eq!(
        (a[0].name.as_str(), a[0].stale, a[0].lock),
        ("fall", false, Some(LockState::Locked))
    );
    let l = c.locks().unwrap();
    let l = l.iter().find(|l| l.kind == Kind::Assumption).unwrap();
    assert_eq!(
        (l.name.as_str(), l.source.as_str()),
        ("fall", "(assume-total fall)")
    );
    assert_eq!(c.lock_state(Kind::Assumption, "down").unwrap(), None);
    assert_eq!(ty(&c, "fall"), "(-> Int Int)");
    // Still locked under its new name.
    assert_eq!(c.unassume("fall").unwrap_err()[0].code, "spec.locked");
    // An undefined name is still not found.
    let e = c.rename(Kind::Term, "down", "rise").unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
}

#[test]
fn moving_a_namespace_moves_its_assumptions() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace old)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)",
    )
    .unwrap();
    c.rename_namespace("old", "new").unwrap();
    let a = c.assumptions().unwrap();
    assert_eq!((a[0].name.as_str(), a[0].stale), ("new.down", false));
    assert_eq!(ty(&c, "new.down"), "(-> Int Int)");
}

#[test]
fn sources_include_assumptions_in_display_form() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace geo)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)",
    )
    .unwrap();
    let s = c.sources().unwrap();
    let a = s
        .iter()
        .find(|s| s.kind == Kind::Assumption)
        .expect("listed");
    assert_eq!(a.name, "geo.down");
    assert_eq!(a.source, "(namespace geo)\n(assume-total down)");
}

#[test]
fn a_library_carries_its_assumptions_read_only() {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(
        "(namespace m)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)",
    )
    .unwrap();
    let b = dev.pack("m", Some("m"), Some("1.0.0")).unwrap();
    let a = b
        .sources
        .iter()
        .find(|s| s.kind == Kind::Assumption)
        .expect("packed");
    assert_eq!(
        (a.name.as_str(), a.source.as_str()),
        ("down", "(assume-total down)")
    );
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&b, None, "test").unwrap();
    assert_eq!(ty(&c, "lib.m.down"), "(-> Int Int)");
    assert_eq!(c.assumptions().unwrap()[0].name, "lib.m.down");
    assert_eq!(
        c.unassume("lib.m.down").unwrap_err()[0].code,
        "lib.read_only"
    );
    assert_eq!(
        c.define("(assume-total lib.m.down)").unwrap_err()[0].code,
        "lib.read_only"
    );
    // Not exported by name: the library travels as its bundle.
    assert!(
        c.sources()
            .unwrap()
            .iter()
            .all(|s| s.kind != Kind::Assumption)
    );
}

#[test]
fn upgrading_a_library_without_its_assumption_puts_div_back_on_users() {
    let lib = "(namespace m)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))";
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(&format!("{lib}\n(assume-total down)")).unwrap();
    let v1 = dev.pack("m", Some("m"), Some("1.0.0")).unwrap();
    let mut dev2 = Codebase::open_in_memory().unwrap();
    dev2.define(lib).unwrap();
    let v2 = dev2.pack("m", Some("m"), Some("2.0.0")).unwrap();
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&v1, None, "test").unwrap();
    c.define("(def use (fn (n) (lib.m.down n)))").unwrap();
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
    let up = c.upgrade("lib.m", &v2, "test", false).unwrap();
    assert!(
        up.removed
            .contains(&(Kind::Assumption, "lib.m.down".to_string()))
    );
    assert_eq!(ty(&c, "lib.m.down"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "use"), "(-> Int (! [div] Int))");
    c.upgrade("lib.m", &v1, "test", false).unwrap();
    assert_eq!(ty(&c, "use"), "(-> Int Int)");
}

#[test]
fn upgrading_a_library_that_drops_an_assumed_definition_puts_its_users_in_todo() {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(
        "(namespace m)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)",
    )
    .unwrap();
    let v1 = dev.pack("m", Some("m"), Some("1.0.0")).unwrap();
    let mut dev2 = Codebase::open_in_memory().unwrap();
    dev2.define("(namespace m)\n(def one (fn (n) 1))").unwrap();
    let v2 = dev2.pack("m", Some("m"), Some("2.0.0")).unwrap();
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&v1, None, "test").unwrap();
    c.define("(def use (fn (n) (lib.m.down n)))").unwrap();
    let up = c.upgrade("lib.m", &v2, "test", false).unwrap();
    let t: Vec<_> = up.todo.iter().filter(|t| t.name == "use").collect();
    assert_eq!(t.len(), 1, "{:?}", up.todo);
    assert!(t[0].reason.starts_with("lib.removed"), "{}", t[0].reason);
    assert!(c.assumptions().unwrap().is_empty());
}
