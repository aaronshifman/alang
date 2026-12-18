//! W1b §2: `patch` replaces the subtree at a node path, then updates.

use alang_store::*;

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|d| panic!("{d:#?}"));
    c
}

fn source(c: &Codebase, name: &str) -> String {
    c.view(name).unwrap().source
}

#[test]
fn patch_replaces_a_leaf() {
    let mut c = cb("(def f (fn (x) (if (< x 2) x (+ x 1))))");
    let u = c
        .patch("f", "f/body/fn-body/else/arg[1]", "2", None)
        .unwrap();
    assert_eq!(u.moved[0].name, "f");
    assert_eq!(source(&c, "f"), "(def f (fn (x) (if (< x 2) x (+ x 2))))");
}

#[test]
fn patch_replaces_a_whole_body_and_breaks_a_dependent_into_todo() {
    let mut c = cb("(def one 1)\n(def two (+ one 1))");
    let u = c.patch("one", "one/body", "\"s\"", None).unwrap();
    assert_eq!(u.moved[0].new_type.as_deref(), Some("String"));
    assert_eq!(u.todo[0].name, "two");
    assert_eq!(c.todo().unwrap()[0].name, "two");
}

#[test]
fn patch_allows_holes_and_they_show_in_todo() {
    let mut c = cb("(def f : (-> Int Int) (fn (x) (+ x 1)))");
    let u = c.patch("f", "f/body/fn-body/arg[1]", "?", None).unwrap();
    assert_eq!(u.todo[0].name, "f");
    assert_eq!(u.todo[0].holes.len(), 1);
}

#[test]
fn a_bad_path_lists_the_steps_at_the_deepest_node() {
    let mut c = cb("(def f (fn (x) (if (< x 2) x (+ x 1))))");
    let e = c
        .patch("f", "f/body/fn-body/elze/arg[0]", "1", None)
        .unwrap_err();
    assert_eq!(e[0].code, "patch.bad_path");
    let hint = e[0].hint.as_deref().unwrap();
    assert!(
        hint.contains("f/body/fn-body") && hint.contains("cond, then, else"),
        "{hint}"
    );
    for bad in ["g/body", "f", "f/type", "f/body/fn-body/cond/head/x"] {
        let e = c.patch("f", bad, "1", None).unwrap_err();
        assert_eq!(e[0].code, "patch.bad_path", "{bad}: {e:?}");
    }
    let mut n = cb("(namespace geo)\n(def h 1)");
    let e = n.patch("geo.h", "g/body", "1", None).unwrap_err();
    let hint = e[0].hint.as_deref().unwrap();
    assert!(hint.contains("`geo.h/`") && hint.contains("`h/`"), "{hint}");
    let e = c.patch("f", "g/body", "1", None).unwrap_err();
    assert!(e[0].hint.as_deref().unwrap().contains("`f/`"), "{e:?}");
    let e = c.patch("f", "f/body/fn-body/elze", "1", None).unwrap_err();
    assert_eq!(e[0].code, "patch.bad_path");
}

#[test]
fn patch_refuses_a_kind_with_no_code_body() {
    let mut c = cb("(data P (P Int))");
    let e = c.patch("P", "P/body", "1", None).unwrap_err();
    assert_eq!(e[0].code, "patch.bad_path");
    assert!(e[0].hint.as_deref().unwrap().contains("update"), "{e:?}");
    let e = c.patch("nope", "nope/body", "1", None).unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
}

#[test]
fn a_stale_at_is_refused_and_a_current_one_accepted() {
    let mut c = cb("(def f (fn (x) (+ x 1)))");
    let old = c.current_member(Kind::Term, "f").unwrap().unwrap();
    let old_short = c.short_hash(&old.hash).unwrap();
    c.patch("f", "f/body/fn-body/arg[1]", "2", Some(&old_short))
        .unwrap();
    let e = c
        .patch("f", "f/body/fn-body/arg[1]", "3", Some(&old_short))
        .unwrap_err();
    assert_eq!(e[0].code, "patch.stale");
    let now = c.current_member(Kind::Term, "f").unwrap().unwrap();
    let now_short = c.short_hash(&now.hash).unwrap();
    assert!(e[0].message.contains(&now_short), "{e:?}");
    // Well-formed but naming another member: stale.
    let wrong_member = format!("#{now_short}:1");
    for bad in [wrong_member.as_str(), "00000000"] {
        let e = c
            .patch("f", "f/body/fn-body/arg[1]", "3", Some(bad))
            .unwrap_err();
        assert_eq!(e[0].code, "patch.stale", "{bad}");
    }
    // Not a hash prefix as results print one: a usage error, naming the current hash.
    let upper = now_short.to_ascii_uppercase();
    let short = &now_short[..7];
    let bad_idx = format!("{now_short}:x");
    for bad in ["zz", "1234", upper.as_str(), short, bad_idx.as_str(), ""] {
        let e = c
            .patch("f", "f/body/fn-body/arg[1]", "3", Some(bad))
            .unwrap_err();
        assert_eq!(e[0].code, "patch.bad_at", "{bad}: {e:?}");
        assert!(e[0].message.contains("8+ lowercase hex"), "{e:?}");
        assert!(e[0].hint.as_deref().unwrap().contains(&now_short), "{e:?}");
    }
    c.patch(
        "f",
        "f/body/fn-body/arg[1]",
        "3",
        Some(&format!("#{now_short}")),
    )
    .unwrap();
}

#[test]
fn a_namespaced_name_takes_its_short_path_root_and_short_names_in_source() {
    let mut c = cb("(namespace geo)\n(def k 2)\n(def scale (fn (x) (* x 1)))");
    c.patch("geo.scale", "scale/body/fn-body/arg[1]", "k", None)
        .unwrap();
    assert!(
        source(&c, "geo.scale").contains("(* x k)"),
        "{}",
        source(&c, "geo.scale")
    );
    c.patch("geo.scale", "geo.scale/body/fn-body/arg[1]", "3", None)
        .unwrap();
}

#[test]
fn a_source_parse_error_has_its_offset_in_the_source() {
    let mut c = cb("(def f (fn (x) x))");
    let e = c.patch("f", "f/body/fn-body", "(+ x", None).unwrap_err();
    assert!(e[0].code.starts_with("parse."), "{e:?}");
    assert!(e[0].offset.is_some());
}

#[test]
fn patch_edits_a_law() {
    let mut c = cb("(def id (fn (x) x))\n(law l (fn (n) (eq (id n) n)))");
    c.patch("l", "l/body/fn-body/arg[1]", "(id n)", None)
        .unwrap();
    assert!(c.view("l").unwrap().source.contains("(eq (id n) (id n))"));
}

#[test]
fn a_refines_law_has_no_body_to_patch() {
    let mut c = cb("(def m (fn (x) x))\n(def g (fn (x) x))\n(refines r g m)");
    let e = c.patch("r", "r/body", "1", None).unwrap_err();
    assert_eq!(e[0].code, "patch.bad_path", "{e:?}");
    assert!(e[0].hint.as_deref().unwrap().contains("update"), "{e:?}");
}

#[test]
fn patching_a_wrapped_def_stores_one_line_source() {
    let mut c = cb(
        "(def sum-three : (-> Int Int Int Int) (fn (first-argument second-argument third-argument) \
         (+ first-argument (+ second-argument third-argument))))",
    );
    assert!(source(&c, "sum-three").contains('\n'));
    c.patch("sum-three", "sum-three/body/fn-body/arg[0]", "1", None)
        .unwrap();
    assert_eq!(
        c.stored_source(Kind::Term, "sum-three").unwrap().unwrap(),
        "(def sum-three : (-> Int Int Int Int) \
         (fn (first-argument second-argument third-argument) \
         (+ 1 (+ second-argument third-argument))))"
    );
}
