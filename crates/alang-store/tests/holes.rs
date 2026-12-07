//! Typed holes in the store (TH1): a definition with holes is stored and waits in todo, and so
//! does everything that reaches it, until the holes are filled.

use alang_store::{Codebase, HOLES_SINCE, Kind, TodoItem};

fn fresh() -> (tempfile::TempDir, Codebase) {
    let dir = tempfile::Builder::new()
        .prefix("th1-store-")
        .tempdir()
        .unwrap();
    let cb = Codebase::open(dir.path().join("c.alang")).unwrap();
    (dir, cb)
}

fn reason<'a>(todo: &'a [TodoItem], name: &str) -> &'a str {
    &todo
        .iter()
        .find(|t| t.name == name)
        .unwrap_or_else(|| panic!("`{name}` is not in todo: {todo:?}"))
        .reason
}

#[test]
fn a_definition_with_holes_is_stored_in_todo() {
    let (_dir, mut cb) = fresh();
    let d = cb
        .define("(def f : (-> Int Int) (fn (x) (+ x ?)))")
        .unwrap();
    assert_eq!(d.items[0].name, "f");
    let todo = cb.todo().unwrap();
    let t = reason(&todo, "f");
    assert!(t.starts_with("type.hole: `f` has 1 hole: ?1 : Int"), "{t}");
    assert_eq!(d.todo.iter().filter(|t| t.name == "f").count(), 1);
    assert_eq!(d.todo[0].reason, t);
}

#[test]
fn the_summary_lists_every_hole_once_in_number_order() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int Int) (fn (x y) (+ ?acc (+ ? ?acc))))")
        .unwrap();
    assert_eq!(
        reason(&cb.todo().unwrap(), "f"),
        "type.hole: `f` has 2 holes: ?acc : Int, ?2 : Int"
    );
}

#[test]
fn hashes_cover_holes() {
    let (_dir, mut cb) = fresh();
    cb.define("(def a (fn (x) ?))").unwrap();
    cb.define("(def b (fn (x) ?k))").unwrap();
    cb.define("(def c (fn (x) ?))").unwrap();
    let h = |n: &str| cb.view(n).unwrap().item.hash;
    assert_ne!(h("a"), h("b"));
    assert_eq!(h("a"), h("c"));
}

#[test]
fn dependents_are_checked_against_the_type_and_wait_for_the_fill() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    let d = cb.define("(def g (fn (y) (f y)))").unwrap();
    assert_eq!(d.items[0].type_text, "(-> Int Int)");
    let g = "type.hole_dependency: depends on a definition with holes (`f`)";
    assert_eq!(reason(&d.todo, "g"), g);
    assert_eq!(reason(&cb.todo().unwrap(), "g"), g);
    // An ill-typed use is still an error.
    assert!(cb.define("(def h (f \"s\"))").is_err());
}

#[test]
fn transitive_dependents_wait_too() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    cb.define("(def h (fn (z) (g z)))").unwrap();
    assert_eq!(
        reason(&cb.todo().unwrap(), "h"),
        "type.hole_dependency: depends on a definition with holes (`f`)"
    );
}

#[test]
fn a_recursive_sibling_of_a_definition_with_holes_waits_too() {
    // `deps` holds a group's edges between its own members, so `f` reaches `g`'s holes.
    let (_dir, mut cb) = fresh();
    let d = cb
        .define("(def f (fn (x) (g x))) (def g (fn (x) (if true ? (f x))))")
        .unwrap();
    let todo = cb.todo().unwrap();
    assert!(reason(&todo, "g").starts_with("type.hole: `g` has 1 hole: ?1"));
    assert_eq!(
        reason(&todo, "f"),
        "type.hole_dependency: depends on a definition with holes (`g`)"
    );
    assert_eq!(d.todo.len(), 2, "{:?}", d.todo);
}

#[test]
fn a_property_using_a_definition_with_holes_waits_too() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    let d = cb
        .define(
            "(law same (fn (x) (eq (f x) (f x))))\n\
             (spec f : (-> Int Int) (prop ok (fn (x) (eq (f x) (f x)))))",
        )
        .unwrap();
    let dep = "type.hole_dependency: depends on a definition with holes (`f`)";
    let todo = cb.todo().unwrap();
    let law = todo
        .iter()
        .find(|t| t.kind == Kind::Law && t.name == "same")
        .unwrap();
    assert_eq!(law.reason, dep);
    // A spec row takes its target as the implementation under check, not through `deps`: it
    // is not in todo (checks skip a target with holes instead).
    assert!(!todo.iter().any(|t| t.kind == Kind::Spec), "{todo:?}");
    assert!(d.todo.iter().any(|t| t.kind == Kind::Law), "{:?}", d.todo);
    // Filling the hole releases them.
    cb.update("f", "(def f : (-> Int Int) (fn (x) x))").unwrap();
    let todo = cb.todo().unwrap();
    assert!(
        !todo.iter().any(|t| t.reason.starts_with("type.hole")),
        "{todo:?}"
    );
}

#[test]
fn updating_away_the_holes_clears_todo_for_it_and_its_dependents() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    cb.define("(def h (fn (z) (g z)))").unwrap();
    let u = cb
        .update("f", "(def f : (-> Int Int) (fn (x) (+ x 1)))")
        .unwrap();
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    assert!(cb.todo().unwrap().is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn updating_in_a_hole_sends_dependents_to_todo() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) x)) (def g (fn (y) (f y)))")
        .unwrap();
    let u = cb.update("f", "(def f : (-> Int Int) (fn (x) ?))").unwrap();
    let names: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    assert!(names.contains(&"f") && names.contains(&"g"), "{names:?}");
    assert_eq!(u.todo.len(), 2, "each once: {:?}", u.todo);
    assert!(reason(&u.todo, "f").starts_with("type.hole: `f` has 1 hole: ?1 : Int"));
}

#[test]
fn updating_one_hole_away_keeps_the_entry_current() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ ? ?)))")
        .unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    let u = cb
        .update("f", "(def f : (-> Int Int) (fn (x) (+ x ?)))")
        .unwrap();
    assert!(reason(&u.todo, "f").starts_with("type.hole: `f` has 1 hole: ?1 : Int"));
    let todo = cb.todo().unwrap();
    assert!(reason(&todo, "f").starts_with("type.hole: `f` has 1 hole"));
    assert!(reason(&todo, "g").starts_with("type.hole_dependency"));
}

#[test]
fn export_keeps_definitions_with_holes() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ x ?)))")
        .unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    let sources = cb.sources().unwrap();
    let f = sources.iter().find(|s| s.name == "f").unwrap();
    assert_eq!(f.source, "(def f : (-> Int Int) (fn (x) (+ x ?)))");
    // Importing them into a fresh image gives the same hashes and todo entries.
    let (_dir2, mut other) = fresh();
    let texts: Vec<&str> = sources.iter().map(|s| s.source.as_str()).collect();
    let d = other.import_batches(&texts).unwrap();
    assert_eq!(d.todo.len(), 2, "{:?}", d.todo);
    for n in ["f", "g"] {
        assert_eq!(
            other.view(n).unwrap().item.hash,
            cb.view(n).unwrap().item.hash
        );
    }
    let (a, b) = (cb.todo().unwrap(), other.todo().unwrap());
    assert_eq!(a, b);
}

#[test]
fn a_name_in_todo_for_another_reason_still_blocks_export() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) x)) (def g (fn (y) (f y)))")
        .unwrap();
    cb.update("f", "(def f : (-> Bool Bool) (fn (x) x))")
        .unwrap();
    let e = cb.sources().unwrap_err();
    assert_eq!(e.code, "export.todo_pending");
}

/// Encoding a hole-free definition is as before TH1: this hash was computed on main before it.
#[test]
fn stored_bytes_without_holes_are_unchanged() {
    let (_dir, mut cb) = fresh();
    cb.define("(def inc : (-> Int Int) (fn (x) (+ x 1)))")
        .unwrap();
    assert_eq!(cb.view("inc").unwrap().item.hash.to_string(), INC_HASH);
}

const INC_HASH: &str = "7bd0e48c3d5aea47082530d41de759d50a2f5012b15517679359560e785b7031";

/// An image older than `HOLES_SINCE` whose sources use a symbol starting with `?`: it would
/// re-read as a hole, so `alang migrate` refuses it (`refuse_late_keywords`), naming the uses.
#[test]
fn a_hole_reaching_migration_is_refused() {
    let (dir, mut cb) = fresh();
    cb.define("(def q 1)\n(def user (fn (x) (+ x q)))\n(def plain (fn (y) y))")
        .unwrap();
    drop(cb);
    let p = dir.path().join("c.alang");
    let sql = format!(
        "UPDATE names SET name = '?q', source = '(def ?q 1)' WHERE kind = 'term' AND name = 'q';
         UPDATE members SET display_name = '?q', source = '(def ?q 1)' WHERE display_name = 'q';
         UPDATE names SET source = '(def user (fn (x) (+ x ?q)))' WHERE name = 'user';
         UPDATE members SET source = '(def user (fn (x) (+ x ?q)))' WHERE display_name = 'user';
         PRAGMA user_version = {};",
        HOLES_SINCE - 1
    );
    rusqlite::Connection::open(&p)
        .unwrap()
        .execute_batch(&sql)
        .unwrap();
    let old = Codebase::open_legacy(&p).unwrap();
    let e = old.refuse_late_keywords().unwrap_err();
    assert_eq!(e.code, "parse.reserved_word");
    assert!(
        e.message.contains(
            "term `?q` (uses `?q`, which is now a typed hole), \
             term `user` (uses `?q`, which is now a typed hole)"
        ),
        "{}",
        e.message
    );
    assert!(!e.message.contains("plain"), "{}", e.message);
    drop(old);
    // A current image is not scanned for them.
    rusqlite::Connection::open(&p)
        .unwrap()
        .execute_batch(&format!("PRAGMA user_version = {HOLES_SINCE};"))
        .unwrap();
    assert!(
        Codebase::open_legacy(&p)
            .unwrap()
            .refuse_late_keywords()
            .is_ok()
    );
}

#[test]
fn a_dependent_of_an_unnamed_version_with_holes_names_it_by_its_display_name() {
    // `g` stays in todo on `f`'s old member (its type changed); `h`, defined on `g`, reaches
    // that member, which no name points at any more.
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    cb.update("f", "(def f : (-> Bool Bool) (fn (x) x))")
        .unwrap();
    let d = cb.define("(def h (fn (z) (g z)))").unwrap();
    assert_eq!(
        reason(&d.todo, "h"),
        "type.hole_dependency: depends on a definition with holes (`f`)"
    );
}

#[test]
fn todo_entries_follow_a_rename() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    cb.rename(Kind::Term, "f", "f2").unwrap();
    let todo = cb.todo().unwrap();
    assert!(
        reason(&todo, "f2").starts_with("type.hole: `f2` has 1 hole: ?1 : Int"),
        "{todo:?}"
    );
    assert_eq!(
        reason(&todo, "g"),
        "type.hole_dependency: depends on a definition with holes (`f2`)"
    );
    // And a namespace move.
    cb.define("(def geo.k : (-> Int Int) (fn (x) (+ x ?)))\n(def geo.user (fn (x) (geo.k x)))")
        .unwrap();
    cb.rename_namespace("geo", "shapes").unwrap();
    let todo = cb.todo().unwrap();
    assert!(reason(&todo, "shapes.k").starts_with("type.hole: `shapes.k` has 1 hole"));
    assert_eq!(
        reason(&todo, "shapes.user"),
        "type.hole_dependency: depends on a definition with holes (`shapes.k`)"
    );
}

#[test]
fn a_law_updated_to_use_a_definition_with_holes_is_in_the_reply() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?)) (def id (fn (x) x))")
        .unwrap();
    cb.define("(law same (fn (x) (eq (id x) (id x))))").unwrap();
    assert!(cb.todo().unwrap().iter().all(|t| t.name != "same"));
    let u = cb
        .update("same", "(law same (fn (x) (eq (f x) (f x))))")
        .unwrap();
    let law = u.todo.iter().find(|t| t.kind == Kind::Law).unwrap();
    assert_eq!(
        law.reason,
        "type.hole_dependency: depends on a definition with holes (`f`)"
    );
}
