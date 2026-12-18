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
    // The mutation's own entry carries the reports `todo` gives.
    assert_eq!(d.todo[0].holes, todo[0].holes);
    assert_eq!(d.todo[0].holes[0].label, "?1");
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

#[test]
fn view_and_todo_show_the_holes() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int String Int) (fn (n s) (+ ?acc ?)))")
        .unwrap();
    let v = cb.view("f").unwrap();
    assert_eq!(v.holes.len(), 2);
    let acc = &v.holes[0];
    assert_eq!((acc.label.as_str(), acc.expected.as_str()), ("?acc", "Int"));
    assert_eq!((acc.number, acc.name.as_deref()), (1, Some("acc")));
    assert_eq!(acc.locals[0], ("s".to_string(), "String".to_string()));
    assert_eq!(acc.candidates[0], "n");
    let sp = &acc.spans[0];
    assert_eq!(&v.source[sp.start..sp.end], "?acc");
    let two = &v.holes[1];
    assert_eq!(two.label, "?2");
    assert_eq!(&v.source[two.spans[0].start..two.spans[0].end], "?");
    let t = cb.todo().unwrap();
    assert_eq!(t.iter().find(|t| t.name == "f").unwrap().holes, v.holes);
}

#[test]
fn a_named_hole_has_a_span_per_occurrence() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ ?n (* ? ?n))))")
        .unwrap();
    let v = cb.view("f").unwrap();
    let labels: Vec<&str> = v.holes.iter().map(|h| h.label.as_str()).collect();
    assert_eq!(labels, ["?n", "?2"]);
    let n = &v.holes[0];
    assert_eq!(n.spans.len(), 2);
    assert_eq!(n.paths.len(), 2);
    for sp in &n.spans {
        assert_eq!(&v.source[sp.start..sp.end], "?n");
    }
    assert!(n.spans[0].start < v.holes[1].spans[0].start);
    assert!(v.holes[1].spans[0].start < n.spans[1].start);
    // Line and column, 1-based, count from the start of `view`'s text.
    let line = v.source.lines().nth(n.spans[0].line as usize - 1).unwrap();
    let col = n.spans[0].column as usize - 1;
    assert_eq!(&line[col..col + 2], "?n");
}

#[test]
fn reports_use_the_names_view_prints() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(namespace geo) (data (Bag a) (Empty) (One a)) (data Pt (Pt Int Int)) \
         (def mk (fn (n) (Pt n n))) \
         (def f : (-> Int (Bag Int) (Bag Pt)) (fn (n b) (One ?p)))",
    )
    .unwrap();
    let v = cb.view("geo.f").unwrap();
    assert!(v.source.starts_with("(namespace geo)"), "{}", v.source);
    let p = &v.holes[0];
    assert_eq!(p.expected, "Pt");
    assert_eq!(p.locals[0], ("b".to_string(), "(Bag Int)".to_string()));
    assert_eq!(p.candidates, ["(mk n)"]);
    assert_eq!(&v.source[p.spans[0].start..p.spans[0].end], "?p");
    let todo = cb.todo().unwrap();
    let t = todo.iter().find(|t| t.name == "geo.f").unwrap();
    assert_eq!(t.holes, v.holes);
    // At the root, where `Pt` and `mk` are root names, geo's are written in full.
    cb.define(
        "(data Pt (Origin)) (def mk (fn (s) (string-append s s))) \
         (def g : (-> Int (geo.Bag geo.Pt)) (fn (x) (geo.One ?)))",
    )
    .unwrap();
    let g = &cb.view("g").unwrap().holes[0];
    assert_eq!(g.expected, "geo.Pt");
    assert_eq!(g.candidates, ["(geo.mk x)"]);
}

#[test]
fn view_of_a_definition_without_holes_has_none() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?)) (def g (fn (y) (f y)))")
        .unwrap();
    assert!(cb.view("g").unwrap().holes.is_empty());
    let todo = cb.todo().unwrap();
    assert!(
        todo.iter()
            .find(|t| t.name == "g")
            .unwrap()
            .holes
            .is_empty()
    );
}

#[test]
fn fill_replaces_a_numbered_hole_and_rechecks() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ ? ?)))")
        .unwrap();
    let u = cb.fill("f", "2", "1").unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.name == "f" && t.reason.contains("1 hole: ?1 : Int")),
        "{:?}",
        u.todo
    );
    let u = cb.fill("f", "?1", "x").unwrap();
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    assert!(cb.todo().unwrap().is_empty());
    assert!(cb.view("f").unwrap().source.contains("(+ x 1)"));
}

#[test]
fn fill_replaces_every_occurrence_of_a_named_hole() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ ?n (* 2 ?n))))")
        .unwrap();
    cb.fill("f", "n", "x").unwrap();
    assert!(cb.view("f").unwrap().source.contains("(+ x (* 2 x))"));
    // By its number too, and with the `?`.
    cb.define("(def g : (-> Int Int) (fn (x) (+ ?n (* ? ?n))))")
        .unwrap();
    cb.fill("g", "?1", "x").unwrap();
    assert!(cb.view("g").unwrap().source.contains("(+ x (* ? x))"));
    cb.define("(def h : (-> Int Int) (fn (x) (+ ? (* 2 ?n))))")
        .unwrap();
    cb.fill("h", "?n", "x").unwrap();
    assert!(cb.view("h").unwrap().source.contains("(+ ? (* 2 x))"));
}

#[test]
fn filling_clears_dependents() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.define("(def g (fn (y) (f y)))").unwrap();
    let u = cb.fill("f", "1", "x").unwrap();
    assert!(u.todo.is_empty());
    assert!(cb.todo().unwrap().is_empty());
}

#[test]
fn fill_may_leave_new_holes() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    cb.fill("f", "1", "(+ ? ?)").unwrap();
    assert_eq!(cb.view("f").unwrap().holes.len(), 2);
}

#[test]
fn fill_prints_the_expression_canonically() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ ? 1)))")
        .unwrap();
    // A comment in the fill can't swallow the rest of the line.
    cb.fill("f", "1", "  (* x\n 2) ; double").unwrap();
    assert!(cb.view("f").unwrap().source.contains("(+ (* x 2) 1)"));
}

#[test]
fn fill_errors() {
    let (_dir, mut cb) = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?)) (def g (fn (x) x)) (data T (A))")
        .unwrap();
    let code = |r: Result<_, Vec<alang_syntax::Diagnostic>>| r.unwrap_err()[0].code.clone();
    assert_eq!(code(cb.fill("f", "2", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("f", "0", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("f", "+1", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("f", "?k", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("g", "1", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("nope", "1", "x")), "store.not_found");
    // A data type has no holes, but it is there.
    assert_eq!(code(cb.fill("T", "1", "x")), "store.no_such_hole");
    assert_eq!(code(cb.fill("f", "1", "x y")), "parse.expected_one_expr");
    assert_eq!(code(cb.fill("f", "1", "\"s\"")), "type.mismatch");
    let e = cb.fill("f", "2", "x").unwrap_err();
    assert!(
        e[0].hint.as_deref().unwrap_or("").contains("number"),
        "{e:?}"
    );
    // A failed fill changes nothing.
    assert_eq!(cb.view("f").unwrap().holes.len(), 1);
}

#[test]
fn fill_works_in_a_namespace() {
    let (_dir, mut cb) = fresh();
    cb.define("(namespace geo) (def two 2) (def f : (-> Int Int) (fn (x) (+ x ?)))")
        .unwrap();
    cb.fill("geo.f", "1", "two").unwrap();
    assert!(cb.todo().unwrap().is_empty());
    assert!(cb.view("geo.f").unwrap().source.contains("(+ x two)"));
}

#[test]
fn report_effects_use_the_names_view_prints() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(namespace geo) (effect Ask (ask : (-> Int))) \
         (def f : (-> Int (! [Ask io] Int)) (fn (x) (+ (ask) ?)))",
    )
    .unwrap();
    let h = &cb.view("geo.f").unwrap().holes[0];
    assert_eq!(h.effects, "[io Ask]");
    cb.define("(effect Ask (ask : (-> Bool))) (def g : (-> Int (! [geo.Ask] Int)) (fn (x) ?))")
        .unwrap();
    let v = cb.view("g").unwrap();
    assert_eq!(v.holes[0].effects, "[geo.Ask]");
}

#[test]
fn type_variables_generic_locals_and_rows_read_back() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(namespace geo) (data (Bag a) (Empty) (One a)) \
         (def f (fn (x) (do (print \"a\") ?))) \
         (def g : (-> Int (! [] Int)) (fn (x) ?)) \
         (def h : (forall (a) (-> a a)) (fn (x) ?)) \
         (def k : (-> Int Int) (fn (n) (let ((wrap (fn (y) (One y)))) ?)))",
    )
    .unwrap();
    let hole = |n: &str| cb.view(n).unwrap().holes.remove(0);
    let f = hole("geo.f");
    assert_eq!(
        (f.expected.as_str(), f.effects.as_str()),
        ("b", "[io exn | e]")
    );
    assert_eq!(hole("geo.g").effects, "[]");
    let h = hole("geo.h");
    assert_eq!((h.expected.as_str(), h.effects.as_str()), ("a", "e"));
    assert_eq!(h.locals, [("x".to_string(), "a".to_string())]);
    let k = hole("geo.k");
    assert_eq!(
        k.locals[0],
        (
            "wrap".to_string(),
            "(forall (a) (-> a (Bag a)))".to_string()
        )
    );
}

#[test]
fn a_local_hides_a_namespace_candidates_short_name() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(namespace geo) (data Pt (Pt Int Int)) (def mk (fn (n) (Pt n n))) \
         (def f : (-> Int geo.Pt) (fn (n) ?)) \
         (def g : (-> Int geo.Pt) (fn (mk) (let ((n 1)) ?)))",
    )
    .unwrap();
    assert!(
        cb.view("geo.f").unwrap().holes[0]
            .candidates
            .contains(&"(mk n)".to_string())
    );
    // `mk` here is the local: the global is never offered under that name.
    let g = &cb.view("geo.g").unwrap().holes[0];
    assert!(g.candidates.iter().all(|c| !c.starts_with("(mk ")), "{g:?}");
}

#[test]
fn a_definition_that_no_longer_checks_shows_no_reports() {
    let (_dir, mut cb) = fresh();
    cb.define("(def g (fn (x) (+ x 1))) (def f : (-> Int Int) (fn (x) (+ (g x) ?)))")
        .unwrap();
    cb.update("g", "(def g (fn (x) \"s\"))").unwrap();
    // `f` waits against the new `g`: its stored form no longer checks, so it has no reports,
    // and neither `todo` nor `view` fails over it.
    let todo = cb.todo().unwrap();
    let f = todo.iter().find(|t| t.name == "f").unwrap();
    assert!(f.holes.is_empty(), "{f:?}");
    let v = cb.view("f").unwrap();
    assert!(v.source.contains("?"));
    assert!(v.holes.is_empty());
}

#[test]
fn fill_refuses_a_library_name() {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define("(namespace m)\n(def f : (-> Int Int) (fn (x) (+ x 1)))")
        .unwrap();
    let b = dev.pack("m", Some("m"), Some("1.0.0")).unwrap();
    let (_dir, mut cb) = fresh();
    cb.install(&b, None, "test").unwrap();
    let e = cb.fill("lib.m.f", "1", "x").unwrap_err();
    assert_eq!(e[0].code, "lib.read_only");
}

const PAIR: &str = "(def f : (-> Int Int) (fn (x) ?)) (def g : (-> Int Int) (fn (y) (+ (f y) ?)))";

#[test]
fn todo_reports_match_view_for_definitions_with_holes_that_use_each_other() {
    for src in [
        PAIR,
        "(def f (fn (x) ?)) (def g (fn (y) (+ (f y) ?)))",
        "(def f : (-> Int Int) (fn (x) (+ (g x) ?))) \
         (def g : (-> Int Int) (fn (y) (+ (f y) ?)))",
        // In one batch, `f`'s claim would be dropped and `g` would see `div`.
        "(def f (fn (n) (if (<= n 0) ? (f (- n 1))))) (assume-total f) \
         (def g (fn (y) (+ (f y) ?k)))",
    ] {
        let (_dir, mut cb) = fresh();
        cb.define(src).unwrap();
        let todo = cb.todo().unwrap();
        for n in ["f", "g"] {
            let t = todo.iter().find(|t| t.name == n).unwrap();
            assert!(!t.holes.is_empty(), "{t:?}");
            assert_eq!(t.holes, cb.view(n).unwrap().holes, "{n} in {src}");
        }
    }
}

#[test]
fn a_candidate_that_reaches_the_definition_is_dropped() {
    let (_dir, mut cb) = fresh();
    cb.define(PAIR).unwrap();
    let f = cb.view("f").unwrap().holes.remove(0);
    assert!(!f.candidates.iter().any(|c| c == "(g x)"), "{f:?}");
    assert!(!f.candidates.is_empty());
    let todo = cb.todo().unwrap();
    let t = todo.iter().find(|t| t.name == "f").unwrap();
    assert_eq!(t.holes[0].candidates, f.candidates);
    // Every candidate left is a fill that goes through.
    for c in &f.candidates {
        let (_dir, mut cb) = fresh();
        cb.define(PAIR).unwrap();
        cb.fill("f", "1", c)
            .unwrap_or_else(|e| panic!("filling with {c}: {e:?}"));
    }
}

#[test]
fn a_hole_in_a_wrapped_term_is_found_on_its_line() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(def g : (-> Int Int Int Int) (fn (first-argument second-argument third-argument) \
         (+ first-argument (+ second-argument (* third-argument ?h)))))",
    )
    .unwrap();
    let v = cb.view("g").unwrap();
    assert!(v.source.contains('\n'), "{}", v.source);
    let h = &v.holes[0];
    assert_eq!(h.label, "?h");
    let sp = &h.spans[0];
    assert_eq!(&v.source[sp.start..sp.end], "?h");
    assert!(sp.line > 1, "{sp:?} in {}", v.source);
    let line = v.source.lines().nth(sp.line as usize - 1).unwrap();
    let col = sp.column as usize - 1;
    assert_eq!(&line[col..col + 2], "?h");
}

/// In a namespace, `view`'s text opens with a `(namespace ns)` header line, and a hole's span,
/// line and column count from the start of that text (PP1 review).
#[test]
fn a_hole_in_a_wrapped_namespaced_term_counts_the_header_line() {
    let (_dir, mut cb) = fresh();
    cb.define(
        "(namespace ns) (def g : (-> Int Int Int Int) \
         (fn (first-argument second-argument third-argument) \
         (+ first-argument (+ second-argument (* third-argument ?h)))))",
    )
    .unwrap();
    let v = cb.view("ns.g").unwrap();
    assert_eq!(
        v.source,
        "(namespace ns)\n(def g : (-> Int Int Int Int)\n  \
         (fn (first-argument second-argument third-argument)\n    \
         (+ first-argument (+ second-argument (* third-argument ?h)))))"
    );
    let sp = &v.holes[0].spans[0];
    assert_eq!(&v.source[sp.start..sp.end], "?h");
    assert_eq!((sp.line, sp.column), (4, 60), "{sp:?}");
}
