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
