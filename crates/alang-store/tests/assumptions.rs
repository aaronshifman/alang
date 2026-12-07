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

/// As with locked spec properties (review R2): the lock would follow the term off the name it
/// was locked under.
#[test]
fn a_term_with_a_locked_assumption_is_not_renamed() {
    let mut c = with_down();
    c.define("(assume-total down)").unwrap();
    c.lock("down").unwrap();
    let ds = c.rename(Kind::Term, "down", "fall").unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(
        ds[0].message.contains("(assume-total down)"),
        "{}",
        ds[0].message
    );
    let a = c.assumptions().unwrap();
    assert_eq!(
        (a[0].name.as_str(), a[0].stale, a[0].lock),
        ("down", false, Some(LockState::Locked))
    );
    assert!(c.view("fall").is_err());
    // An undefined name is still not found.
    let e = c.rename(Kind::Term, "rise", "climb").unwrap_err();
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

const PURE_USER: &str = "(def use-down : (-> Int (! [] Int)) (fn (n) (+ 1 (down n))))";

#[test]
fn an_assumption_applies_within_its_own_batch() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = c
        .define(&format!(
            "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n{PURE_USER}"
        ))
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ty(&c, "use-down"), "(-> Int Int)");
    let down = d
        .items
        .iter()
        .find(|i| i.name == "down" && i.kind == Kind::Term)
        .unwrap();
    assert_eq!(down.type_text, "(-> Int Int)");
    // The stored type and hash are unchanged (A11): unassume puts div back.
    let e = c.unassume("down").unwrap();
    assert!(e.todo.iter().any(|t| t.name == "use-down"), "{e:?}");
}

#[test]
fn an_assumption_about_a_stored_term_applies_to_code_in_its_batch() {
    let mut c = with_down();
    c.define(&format!("(assume-total down)\n{PURE_USER}"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ty(&c, "use-down"), "(-> Int Int)");
}

#[test]
fn a_spec_with_a_closed_row_sees_an_assumption_in_its_batch() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = c
        .define(
            "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n\
             (spec down : (-> Int (! [] Int)) (prop zero (fn (n) (eq (down 0) 0))))",
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(d.items.iter().any(|i| i.kind == Kind::Spec));
}

/// Each assumption of a batch re-checks its dependents. Re-checked while a later assumption of
/// the batch was not stored yet, `g` (through `h`, which calls `count`) moved to a member with
/// `div`, was assumed there, then moved back once `count`'s assumption was stored: `g`'s claim
/// was stale straight after the define, and depended on the order of the batch.
#[test]
fn an_assumption_stays_fresh_whatever_the_order_of_its_batch() {
    let a = "(def f (fn (n) (if (<= n 0) 0 (f (- n 1)))))\n(assume-total f)\n\
             (def h (fn (n) (count (f n))))\n\
             (def g (fn (n) (if (<= (h n) 0) 0 (g (- n 1)))))\n(assume-total g)";
    let b = "(def count (fn (n) (if (<= n 0) 0 (count (- n 1)))))\n(assume-total count)";
    for srcs in [[a, b], [b, a]] {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define_batches(&srcs).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
        assert!(c.assumptions().unwrap().iter().all(|x| !x.stale));
        assert_eq!(ty(&c, "g"), "(-> Int Int)");
    }
}

/// Stored `down` and `use` (which calls `down`) assumed in one batch: the re-check after both
/// are stored moves `use` (its `div` goes), so its claim must follow it to the new member.
#[test]
fn batch_assumptions_on_stored_terms_stay_fresh_in_either_order() {
    for batch in [
        "(assume-total down)\n(assume-total use)",
        "(assume-total use)\n(assume-total down)",
    ] {
        let mut c = with_down();
        let d = c.define(batch).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            c.todo().unwrap().is_empty(),
            "{batch}: {:?}",
            c.todo().unwrap()
        );
        let all = c.assumptions().unwrap();
        assert_eq!(all.len(), 2);
        assert!(all.iter().all(|a| !a.stale), "{batch}: {all:?}");
        assert_eq!(ty(&c, "use"), "(-> Int Int)");
        assert_eq!(ty(&c, "down"), "(-> Int Int)");
        // The reported items name the members the claims are stored for.
        for a in &all {
            let item = d
                .items
                .iter()
                .find(|i| i.kind == Kind::Assumption && i.name == a.name)
                .unwrap();
            let stored = c
                .ls(&a.name)
                .unwrap()
                .into_iter()
                .find(|i| i.kind == Kind::Assumption && i.name == a.name)
                .unwrap();
            assert_eq!(
                (item.hash, item.idx),
                (stored.hash, stored.idx),
                "{batch}: {}",
                a.name
            );
        }
    }
}

#[test]
fn an_assumption_about_nothing_in_the_batch_or_store_is_still_unknown() {
    let mut c = Codebase::open_in_memory().unwrap();
    let e = c.define("(assume-total nope)\n(def k 1)").unwrap_err();
    assert_eq!(e[0].code, "effect.assume_unknown");
    assert!(c.ls("k").unwrap().is_empty());
}

#[test]
fn a_library_with_an_assumption_and_a_pure_user_packs_and_installs() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!(
        "(namespace mylib)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n{PURE_USER}"
    ))
    .unwrap();
    let b = c.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut d = Codebase::open_in_memory().unwrap();
    d.install(&b, Some("lib.m"), "test")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ty(&d, "lib.m.use-down"), "(-> Int Int)");
}

#[test]
fn define_reports_every_item_with_the_batch_assumption_applied() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = c
        .define(
            "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n\
             (law same (fn (n) (eq (down n) (down n))))",
        )
        .unwrap();
    for i in &d.items {
        let now = c
            .ls(&i.name)
            .unwrap()
            .into_iter()
            .find(|j| j.kind == i.kind && j.name == i.name)
            .unwrap();
        assert_eq!(
            (i.hash, i.idx, &i.type_text),
            (now.hash, now.idx, &now.type_text)
        );
        assert!(!i.type_text.contains("div"), "{i:?}");
    }
}

/// An assumed helper and a caller annotated without `div` (the shape of std's `int.pow` and
/// `int.internal.pow-up`), plus `outer`, which calls the caller.
const PINNED: &str = "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
                      (assume-total down)\n\
                      (def pinned : (-> Int (! [] Int)) (fn (n) (+ 1 (down n))))\n\
                      (def outer : (-> Int (! [] Int)) (fn (n) (pinned n)))";

const MUTANT: &str = "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))";

fn todo_reason(c: &Codebase, name: &str) -> Option<String> {
    c.todo()
        .unwrap()
        .into_iter()
        .find(|t| t.kind == Kind::Term && t.name == name)
        .map(|t| t.reason)
}

fn member(c: &Codebase, name: &str) -> MemberRef {
    c.current_member(Kind::Term, name).unwrap().unwrap()
}

/// `PINNED` after a change to `down`: its assumption is stale, so `pinned` gains div and goes
/// to todo, still bound to the version that uses `down`'s old one.
fn pinned_in_todo() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(PINNED).unwrap();
    c.update("down", MUTANT).unwrap();
    let reason = todo_reason(&c, "pinned").expect("the caller goes to todo");
    assert!(reason.starts_with("type.effect_mismatch"), "{reason}");
    c
}

#[test]
fn reaffirming_clears_the_callers_its_staleness_left_in_todo() {
    for by_update in [true, false] {
        let mut c = pinned_in_todo();
        let (pinned, outer) = (member(&c, "pinned"), member(&c, "outer"));
        if by_update {
            let up = c.update("down", "(assume-total down)").unwrap();
            assert!(up.todo.is_empty(), "{up:?}");
            assert!(up.moved.iter().any(|m| m.name == "pinned"), "{up:?}");
        } else {
            c.define("(assume-total down)").unwrap();
        }
        assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo());
        assert_eq!(ty(&c, "pinned"), "(-> Int Int)");
        // Both moved onto versions that use the changed `down`.
        assert_ne!(member(&c, "pinned"), pinned);
        assert_ne!(member(&c, "outer"), outer);
    }
}

#[test]
fn reaffirming_reaches_callers_stuck_behind_a_caller_that_moved() {
    // `mid` has no annotation, so it moves to a version with div; `top`, annotated, goes to
    // todo still bound to a version that uses `mid`'s old one, which uses `down`'s old one.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (assume-total down)\n\
         (def mid (fn (n) (+ 1 (down n))))\n\
         (def top : (-> Int (! [] Int)) (fn (n) (mid n)))",
    )
    .unwrap();
    c.update("down", MUTANT).unwrap();
    assert_eq!(ty(&c, "mid"), "(-> Int (! [div] Int))");
    assert!(todo_reason(&c, "top").is_some());
    let top = member(&c, "top");
    c.update("down", "(assume-total down)").unwrap();
    assert_eq!(ty(&c, "mid"), "(-> Int Int)");
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo());
    assert_ne!(member(&c, "top"), top);
}

#[test]
fn a_caller_that_still_fails_after_reaffirming_stays_with_a_fresh_reason() {
    let mut c = pinned_in_todo();
    let pinned = member(&c, "pinned");
    // `down` changes again, now to a Bool: `pinned`, stuck in todo, is not re-checked by that.
    c.update(
        "down",
        "(def down (fn (n) (if (<= n 0) false (down (- n 1)))))",
    )
    .unwrap();
    let stale = todo_reason(&c, "pinned").unwrap();
    assert!(stale.starts_with("type.effect_mismatch"), "{stale}");
    let up = c.update("down", "(assume-total down)").unwrap();
    let fresh = todo_reason(&c, "pinned").expect("it still fails");
    assert_ne!(fresh, stale);
    assert!(!fresh.contains("div"), "{fresh}");
    assert!(
        up.todo
            .iter()
            .any(|t| t.name == "pinned" && t.reason == fresh),
        "{up:?}"
    );
    assert_eq!(member(&c, "pinned"), pinned);
    assert!(c.assumptions().unwrap().iter().all(|a| !a.stale));
}

#[test]
fn reaffirming_reaches_callers_stuck_behind_mutual_recursion() {
    // `ev` and `od` are one group; only `ev` calls `down`. Each has an annotated caller stuck in
    // todo, so whichever the walk meets first, the other is reached through the group.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(data Nat (Z) (S Nat))\n\
         (def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (assume-total down)\n\
         (def ev (fn (n) (match n ((Z) (down 0)) ((S m) (od m)))))\n\
         (def od (fn (n) (match n ((Z) 1) ((S m) (ev m)))))\n\
         (def via-ev : (-> Nat (! [] Int)) (fn (n) (ev n)))\n\
         (def via-od : (-> Nat (! [] Int)) (fn (n) (od n)))",
    )
    .unwrap();
    assert_eq!(ty(&c, "od"), "(-> Nat Int)");
    c.update("down", MUTANT).unwrap();
    assert!(todo_reason(&c, "via-ev").is_some());
    assert!(todo_reason(&c, "via-od").is_some());
    c.update("down", "(assume-total down)").unwrap();
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo());
    assert_eq!(ty(&c, "od"), "(-> Nat Int)");
}

#[test]
fn a_batch_reaffirming_two_claims_leaves_neither_stale() {
    // `b` is assumed too, and stuck on `down`'s old version: the batch's re-check moves it, and
    // its claim is stored again for the new version.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (assume-total down)\n\
         (def b : (-> Int (! [] Int)) (fn (n) (+ 1 (down n))))\n\
         (assume-total b)",
    )
    .unwrap();
    c.update("down", MUTANT).unwrap();
    assert!(todo_reason(&c, "b").is_some(), "{:?}", c.todo());
    let b = member(&c, "b");
    c.define("(assume-total down)\n(assume-total b)").unwrap();
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo());
    assert!(c.assumptions().unwrap().iter().all(|a| !a.stale));
    assert_ne!(member(&c, "b"), b);
    assert_eq!(ty(&c, "b"), "(-> Int Int)");
}

#[test]
fn reaffirming_leaves_todo_entries_that_do_not_reach_the_term_alone() {
    let mut c = pinned_in_todo();
    c.define("(def y (fn () 1))\n(def x (fn () (+ 1 (y))))")
        .unwrap();
    c.update("y", "(def y (fn () true))").unwrap();
    let before = todo_reason(&c, "x").expect("x goes to todo");
    c.update("down", "(assume-total down)").unwrap();
    assert_eq!(todo_reason(&c, "x"), Some(before));
    assert!(todo_reason(&c, "pinned").is_none());
}

/// The claim covers the callee's own recursion, not the functions passed to it: a caller
/// that passes a function that may diverge keeps `div`.
#[test]
fn an_assumed_higher_order_function_passes_its_arguments_div_on() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def h : (forall (e) (-> (-> Int (! [div | e] Int)) Int (! [div | e] Int))) \
         (fn (f k) (if (<= k 0) (f k) (h f (- k 1)))))\n\
         (def loops (fn (x) (loops x)))\n\
         (def top (fn (k) (h loops k)))\n\
         (def lam (fn (k) (h (fn (y) (loops y)) k)))\n\
         (def ok (fn (k) (h (fn (y) (+ y 1)) k)))",
    )
    .unwrap();
    c.define("(assume-total h)").unwrap();
    assert_eq!(
        ty(&c, "h"),
        "(forall (e) (-> (-> Int (! e Int)) Int (! e Int)))"
    );
    assert_eq!(ty(&c, "top"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "lam"), "(-> Int (! [div] Int))");
    assert_eq!(ty(&c, "ok"), "(-> Int Int)");
}

/// A definition that reads a function out of a cell itself keeps its `div` under the claim,
/// after the assumption is stored as well as when the caller comes later: the caller may fill
/// the cell with a closure that calls it. One that reads only an Int keeps the claim.
#[test]
fn an_assumption_on_a_heap_reader_of_a_function_removes_nothing() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def cell : (Ref (-> Int (! [st] Int))) (ref (fn (x) (+ x 1))))\n\
         (def h : (-> Int (! [st div] Int)) (fn (k) ((ref-get cell) k)))\n\
         (def count : (Ref Int) (ref 0))\n\
         (def hc : (-> Int (! [st div] Int)) \
           (fn (k) (if (<= k 0) (ref-get count) (hc (- k 1)))))",
    )
    .unwrap();
    c.define("(assume-total h)\n(assume-total hc)").unwrap();
    assert_eq!(ty(&c, "h"), "(-> Int (! [st div] Int))");
    assert_eq!(ty(&c, "hc"), "(-> Int (! [st] Int))");
    // The knot: a closure that calls `h` no longer fits the cell, whose row has no div.
    let e = c
        .define("(def kn (fn (k) (let ((u (ref-set! (fn (x) (h x)) cell))) (h k))))")
        .unwrap_err();
    assert_eq!(e[0].code, "type.effect_mismatch", "{e:?}");
}
