//! W1b §3: `fix` data on diagnostics.

use alang_store::*;
use alang_syntax::{Diagnostic, EditFix, Fix};

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|d| panic!("{d:#?}"));
    c
}

fn apply(src: &str, f: &EditFix) -> String {
    let mut s = src.to_string();
    s.replace_range(f.offset..f.offset + f.length, &f.replace_with);
    s
}

fn edit(ds: &[Diagnostic]) -> &EditFix {
    match ds[0].fix.as_deref() {
        Some(Fix::Edit(e)) => e,
        other => panic!("{other:?}: {ds:#?}"),
    }
}

#[test]
fn a_failed_define_carries_an_edit_that_makes_it_succeed() {
    let mut c = cb("(def frobnicate (fn (x) x))");
    let src = "(def f (fn (y) (frobnicat y)))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    let e = edit(&ds);
    assert_eq!((e.length, e.replace_with.as_str()), (9, "frobnicate"));
    assert!(ds.iter().all(|d| d.repair.is_none()), "{ds:#?}");
    c.define(&apply(src, e))
        .unwrap_or_else(|d| panic!("{d:#?}"));
}

#[test]
fn a_namespaced_define_gets_an_edit_too() {
    let mut c = cb("(namespace geo)\n(def frobnicate (fn (x) x))");
    let src = "(namespace geo)\n(def f (fn (y) (frobnicat y)))";
    let ds = c.define(src).unwrap_err();
    let fixed = apply(src, edit(&ds));
    c.define(&fixed)
        .unwrap_or_else(|d| panic!("{fixed}: {d:#?}"));
}

#[test]
fn an_unknown_constructor_in_a_pattern_and_in_an_update_get_edits() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n(def g (fn (s) 0))");
    let src = "(def g (fn (s) (match s ((Circle r) r) ((Sqaure w) w))))";
    let ds = c.update("g", src).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_ctor");
    let fixed = apply(src, edit(&ds));
    assert!(fixed.contains("(Square w)"), "{fixed}");
    c.update("g", &fixed).unwrap_or_else(|d| panic!("{d:#?}"));
}

#[test]
fn an_unknown_type_gets_an_edit() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))");
    let src = "(def g : (-> Shpae Int) (fn (s) 0))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_type");
    let fixed = apply(src, edit(&ds));
    c.define(&fixed)
        .unwrap_or_else(|d| panic!("{fixed}: {d:#?}"));
}

#[test]
fn a_failed_patch_edit_is_into_the_patch_source() {
    let mut c = cb("(def frobnicate (fn (x) x))\n(def f (fn (y) (+ y 1)))");
    let src = "(frobnicat y)";
    let ds = c
        .patch("f", "f/body/fn-body/arg[1]", src, None)
        .unwrap_err();
    let e = edit(&ds);
    assert_eq!(e.offset, 1);
    c.patch("f", "f/body/fn-body/arg[1]", &apply(src, e), None)
        .unwrap();
}

#[test]
fn a_failed_fill_carries_no_fix() {
    let mut c = cb("(def frobnicate (fn (x) x))\n(def f (fn (y) ?))");
    let ds = c.fill("f", "?1", "(frobnicat y)").unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    assert!(
        ds.iter().all(|d| d.fix.is_none() && d.repair.is_none()),
        "{ds:#?}"
    );
}

#[test]
fn no_fix_for_arity_or_type_mismatch_or_no_candidate() {
    let mut c = cb("(def two (fn (a b) a))");
    for src in [
        "(def f (two 1))",
        "(def f (+ 1 \"s\"))",
        "(def f (zzzzzzzzzz 1))",
    ] {
        let ds = c.define(src).unwrap_err();
        assert!(ds.iter().all(|d| d.fix.is_none()), "{src}: {ds:#?}");
    }
}

#[test]
fn an_update_naming_its_target_relative_to_its_namespace_gets_an_edit() {
    let mut c = cb("(namespace geo)\n(def frobnicate (fn (x) x))\n(def f (fn (y) y))");
    let src = "(def f (fn (y) (frobnicat y)))";
    let ds = c.update("geo.f", src).unwrap_err();
    let fixed = apply(src, edit(&ds));
    c.update("geo.f", &fixed)
        .unwrap_or_else(|d| panic!("{fixed}: {d:#?}"));
}

#[test]
fn edit_offsets_are_utf8_bytes() {
    let mut c = cb("(def frobnicate (fn (x) x))");
    let src = "; héllo wörld ✓\n(def f (fn (y) (do \"ünï\" (frobnicat y))))";
    let ds = c.define(src).unwrap_err();
    let e = edit(&ds);
    assert_eq!(&src[e.offset..e.offset + e.length], "frobnicat");
    assert_eq!(e.offset, src.find("frobnicat").unwrap());
    c.define(&apply(src, e))
        .unwrap_or_else(|d| panic!("{d:#?}"));
}

#[test]
fn an_unknown_effect_gets_an_edit() {
    let mut c = cb("(effect Ask (ask : (-> Int)))");
    let src = "(def f : (-> Unit (! [Akk] Int)) (fn (u) 1))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(ds[0].code, "type.unknown_effect", "{ds:#?}");
    let fixed = apply(src, edit(&ds));
    assert!(fixed.contains("[Ask]"), "{fixed}");
    c.define(&fixed)
        .unwrap_or_else(|d| panic!("{fixed}: {d:#?}"));
}

#[test]
fn a_todo_entry_from_a_renamed_constructor_carries_a_patch_that_clears_it() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = c
        .update("Shape", "(data Shape (Circle Int) (Squares Int))")
        .unwrap();
    let t = u
        .todo
        .iter()
        .find(|t| t.name == "area")
        .expect("area in todo");
    assert!(t.reason.starts_with("resolve.unknown_ctor"), "{t:?}");
    let f = t.fix.clone().expect("a patch fix");
    assert_eq!(f.name, "area");
    assert_eq!(f.path, "area/body/fn-body");
    assert!(f.source.contains("(Squares w)"), "{f:?}");
    let listed = c.todo().unwrap();
    assert_eq!(
        listed.iter().find(|t| t.name == "area").unwrap().fix,
        Some(f.clone())
    );
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    assert!(c.todo().unwrap().iter().all(|t| t.name != "area"));
}

#[test]
fn a_namespaced_todo_entry_gets_a_patch_that_resolves_where_patch_splices_it() {
    let mut c = cb("(namespace geo)\n\
         (data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = c
        .update("geo.Shape", "(data Shape (Circle Int) (Squares Int))")
        .unwrap();
    let t = u
        .todo
        .iter()
        .find(|t| t.name == "geo.area")
        .expect("area in todo");
    assert!(t.reason.starts_with("resolve.unknown_ctor"), "{t:?}");
    let f = t.fix.clone().expect("a patch fix");
    assert_eq!(f.name, "geo.area");
    // Written as `view` shows `geo.area`: under its namespace, short names.
    assert_eq!(f.path, "geo.area/body/fn-body");
    assert_eq!(f.source, "(match s ((Circle r) r) ((Squares w) w))");
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    assert!(c.todo().unwrap().iter().all(|t| t.name != "geo.area"));
}

#[test]
fn a_todo_entry_with_no_repair_has_no_fix() {
    let mut c = cb("(def one 1)\n(def two (+ one 1))");
    let u = c.update("one", "(def one \"s\")").unwrap();
    assert_eq!(u.todo[0].fix, None);
}

/// `name`'s todo entry after `update`ing `target` with `src`.
fn todo_after(c: &mut Codebase, target: &str, src: &str, name: &str) -> alang_store::TodoItem {
    let u = c.update(target, src).unwrap_or_else(|d| panic!("{d:#?}"));
    u.todo
        .into_iter()
        .find(|t| t.name == name)
        .unwrap_or_else(|| panic!("{name} not in todo"))
}

#[test]
fn a_constructor_in_an_expression_gets_a_patch_at_its_own_node() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n\
         (def mk (fn (n) (if (eq n 0) (Circle 0) (Square n))))");
    let t = todo_after(
        &mut c,
        "Shape",
        "(data Shape (Circle Int) (Squares Int))",
        "mk",
    );
    let f = t.fix.expect("a patch fix");
    assert_eq!(
        (f.path.as_str(), f.source.as_str()),
        ("mk/body/fn-body/else", "(Squares n)")
    );
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    assert!(c.todo().unwrap().iter().all(|t| t.name != "mk"));
}

#[test]
fn a_member_after_the_first_gets_an_at_with_its_index() {
    // The group's types don't mention `Shape`: re-checking one member alone, against its
    // stored sibling, then fails only on the renamed constructor. (When they do, the stored
    // sibling's old `Shape` makes it a `type.mismatch` instead, and there is no fix.)
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n\
         (def ev (fn (n) (if (eq n 0) true (od (- n 1)))))\n\
         (def od (fn (n) (match (Circle n) ((Circle r) (ev r)) ((Square w) false))))");
    let idx = |c: &Codebase, n: &str| c.current_member(Kind::Term, n).unwrap().unwrap().idx;
    // Whichever of the two is member 1 of their group.
    let second = if idx(&c, "od") > 0 { "od" } else { "ev" };
    assert!(idx(&c, second) > 0);
    let u = c
        .update("Shape", "(data Shape (Circle Int) (Squares Int))")
        .unwrap();
    let fixed: Vec<_> = u.todo.iter().filter_map(|t| t.fix.clone()).collect();
    let f = fixed
        .iter()
        .find(|f| f.at.contains(':'))
        .unwrap_or_else(|| panic!("no fix on a member > 0 (second is {second}): {u:#?}"))
        .clone();
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    assert!(
        c.todo()
            .unwrap()
            .iter()
            .all(|t| !t.reason.starts_with("resolve.unknown_ctor")),
        "{:#?}",
        c.todo().unwrap()
    );
}

#[test]
fn an_arity_change_gets_no_fix() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n\
         (def mk (fn (n) (Square n)))");
    let t = todo_after(
        &mut c,
        "Shape",
        "(data Shape (Circle Int) (Square Int Int))",
        "mk",
    );
    assert_eq!(t.fix, None, "{t:?}");
}

#[test]
fn a_non_exhaustive_define_gets_hole_arms_that_land_in_todo() {
    let mut c = cb("(data Shape (Circle Int) (Square Int) (Tri Int))");
    let src = "(def area (fn (s) (match s ((Circle r) r))))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(ds[0].code, "type.non_exhaustive");
    let e = edit(&ds);
    assert_eq!(e.length, 0);
    assert_eq!(e.replace_with, " ((Square _) ?) ((Tri _) ?)");
    let fixed = apply(src, e);
    let d = c.define(&fixed).unwrap_or_else(|d| panic!("{d:#?}"));
    let t = d.todo.iter().find(|t| t.name == "area").unwrap();
    assert_eq!(t.holes.len(), 2, "{t:?}");
    assert!(
        c.todo()
            .unwrap()
            .iter()
            .any(|t| t.name == "area" && t.holes.len() == 2)
    );
}

#[test]
fn a_literal_scrutinee_gets_one_wildcard_arm() {
    let mut c = Codebase::open_in_memory().unwrap();
    let src = "(def f (fn (n) (match n (0 1))))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(edit(&ds).replace_with, " (_ ?)");
}

#[test]
fn a_new_constructor_puts_a_dependent_in_todo_with_a_patch_adding_its_arm() {
    let mut c = cb("(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = c
        .update("Shape", "(data Shape (Circle Int) (Square Int) (Tri Int))")
        .unwrap();
    let t = u
        .todo
        .iter()
        .find(|t| t.name == "area")
        .expect("area in todo");
    assert!(t.reason.starts_with("type.non_exhaustive"), "{t:?}");
    let f = t.fix.clone().expect("a patch fix");
    assert_eq!(f.path, "area/body/fn-body");
    assert!(f.source.ends_with("((Tri _) ?))"), "{f:?}");
    let p = c
        .patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    let t = p.todo.iter().find(|t| t.name == "area").unwrap();
    assert!(t.reason.starts_with("type.hole"), "{t:?}");
    assert_eq!(t.holes.len(), 1);
}

#[test]
fn namespaced_missing_arms_define_and_patch() {
    let mut c = cb("(namespace geo)\n(data Shape (Circle Int) (Square Int))");
    let src = "(namespace geo)\n(def area (fn (s) (match s ((Circle r) r))))";
    let ds = c.define(src).unwrap_err();
    // The checker's names are full, so the edit inserts the qualified constructor.
    assert_eq!(edit(&ds).replace_with, " ((geo.Square _) ?)");
    let fixed = apply(src, edit(&ds));
    c.define(&fixed)
        .unwrap_or_else(|d| panic!("{fixed}: {d:#?}"));
    let mut c = cb("(namespace geo)\n\
         (data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = c
        .update(
            "geo.Shape",
            "(data Shape (Circle Int) (Square Int) (Tri Int))",
        )
        .unwrap();
    let t = u.todo.iter().find(|t| t.name == "geo.area").unwrap();
    let f = t.fix.clone().expect("a patch fix");
    // Shown as `view` shows `geo.area`: short constructor names.
    assert_eq!(
        f.source,
        "(match s ((Circle r) r) ((Square w) w) ((Tri _) ?))"
    );
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
}

/// A codebase with a small fake std mounted where std is, and `src`.
fn with_fake_std(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(namespace lib.std.string)\n(def split (fn (s sep) s))")
        .unwrap();
    c.define("(namespace lib.std.map)\n(def map-get (fn (m k) k))\n(def get (fn (m k) k))")
        .unwrap();
    c.define("(namespace lib.std.json)\n(data Json (JNull) (JStr String))")
        .unwrap();
    if !src.is_empty() {
        c.define(src).unwrap_or_else(|d| panic!("{d:#?}"));
    }
    c
}

#[test]
fn a_hint_rewritten_to_one_std_name_gets_an_edit_to_it() {
    let mut c = with_fake_std("");
    let src = "(def f (fn (s) (string-split s \",\")))";
    let ds = c.define(src).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    assert!(
        ds[0]
            .hint
            .as_deref()
            .unwrap()
            .starts_with("std has `lib.std.string.split`")
    );
    let e = edit(&ds);
    assert_eq!(&src[e.offset..e.offset + e.length], "string-split");
    assert_eq!(e.replace_with, "lib.std.string.split");
    c.define(&apply(src, e))
        .unwrap_or_else(|d| panic!("{d:#?}"));
    // The same under a namespace.
    let src = "(namespace geo)\n(def g (fn (s) (string-split s \",\")))";
    let ds = c.define(src).unwrap_err();
    c.define(&apply(src, edit(&ds)))
        .unwrap_or_else(|d| panic!("{d:#?}"));
}

#[test]
fn a_hint_rewritten_to_two_std_names_gets_no_fix() {
    let mut c = with_fake_std("");
    // `map.gett` is near both std's `map.map-get` and `map.get`.
    let ds = c.define("(def f (fn (m) (map.gett m 1)))").unwrap_err();
    let hint = ds[0].hint.as_deref().unwrap_or("");
    assert!(hint.matches("`lib.std.").count() >= 2, "{ds:#?}");
    assert!(ds[0].fix.is_none(), "{ds:#?}");
}

#[test]
fn a_todo_entry_whose_hint_is_rewritten_to_one_std_name_gets_a_patch_to_it() {
    let mut c = with_fake_std("(data J (JNul) (JX Int))\n(def nil (JNul))");
    let t = todo_after(&mut c, "J", "(data J (Zzzz) (JX Int))", "nil");
    assert!(t.reason.starts_with("resolve.unknown_ctor"), "{t:?}");
    // The re-check's hint is the store's std hint, naming only std's `JNull`.
    let cx = c.eval_context().unwrap();
    let stored = c.stored_source(Kind::Term, "nil").unwrap().unwrap();
    let ds = c.debug_redefinition(&cx, "nil", &stored).unwrap_err();
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("std has `lib.std.json.JNull`: add `(use std.json)` and write `JNull`")
    );
    let f = t.fix.clone().expect("a patch fix");
    // As `view` prints it: a unique suffix.
    assert_eq!(f.source, "(JNull)");
    c.patch(&f.name, &f.path, &f.source, Some(&f.at))
        .unwrap_or_else(|d| panic!("{f:?}: {d:#?}"));
    assert!(c.todo().unwrap().iter().all(|t| t.name != "nil"));
}
