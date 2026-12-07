//! Typed holes (TH1): inference and the basic report.

use alang_syntax::{parse_expr, parse_program};
use alang_types::*;

fn test_env() -> Env {
    Env::new()
}

fn checked(src: &str) -> Checked {
    let forms = parse_program(src).unwrap();
    check_program(&test_env(), &forms).unwrap_or_else(|e| panic!("{e:#?}"))
}

fn reports(src: &str, def: &str) -> Vec<HoleReport> {
    checked(src)
        .defs
        .into_iter()
        .find(|d| d.name == def)
        .unwrap()
        .holes
}

fn locals(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn a_hole_takes_its_contexts_type() {
    let r = reports("(def f : (-> Int Int) (fn (x) (+ x ?)))", "f");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].expected, "Int");
    assert_eq!(r[0].paths, vec!["f/body/fn-body/arg[1]".to_string()]);
    assert_eq!(r[0].locals, locals(&[("x", "Int")]));
    assert_eq!(r[0].label(), "?1");
    assert!(r[0].candidates.is_empty());
}

#[test]
fn an_unconstrained_hole_is_generalized() {
    let c = checked("(def f (fn (x) ?))");
    let d = &c.defs[0];
    assert_eq!(d.holes[0].expected, "b");
    assert_eq!(d.holes[0].locals, locals(&[("x", "a")]));
    // f itself is polymorphic and stored with its holes.
    assert_eq!(d.scheme.vars.len(), 2);
}

#[test]
fn a_hole_as_a_function_gets_an_arrow() {
    let r = reports("(def g : (-> Int String) (fn (n) (? n)))", "g");
    assert_eq!(r[0].expected, "(-> Int String)");
}

#[test]
fn the_effect_row_at_the_hole_is_reported() {
    let r = reports(
        "(def p : (-> String (! [io exn] Unit)) (fn (s) (do (println s) ?)))",
        "p",
    );
    assert_eq!(r[0].expected, "Unit");
    assert_eq!(r[0].effects, "[io exn]");
}

#[test]
fn named_holes_are_one_hole() {
    let r = reports("(def f : (-> Int Int) (fn (x) (+ ?n (* 2 ?n))))", "f");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].name.as_deref(), Some("n"));
    assert_eq!(r[0].label(), "?n");
    assert_eq!(r[0].index, 1);
    assert_eq!(r[0].paths.len(), 2);
}

#[test]
fn named_holes_must_agree() {
    let forms = parse_program("(def f (fn (x) (if ?c (+ ?c 1) 0)))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.mismatch");
    assert!(
        errs[0].hint.as_deref().unwrap_or("").contains("same hole"),
        "{errs:#?}"
    );
}

#[test]
fn locals_shadow_and_hide_by_stage() {
    let r = reports("(def f (fn (x) (let ((x \"s\") (y 1)) ?)))", "f");
    assert_eq!(r[0].locals, locals(&[("y", "Int"), ("x", "String")]));
    // A quoted lambda's parameter is a stage up: not a local of a hole in its splice.
    let r = reports("(def q (fn (y) (quote (fn (z) (splice ?)))))", "q");
    assert_eq!(r[0].locals, locals(&[("y", "a")]));
    assert_eq!(r[0].expected, "(Code b)");
}

#[test]
fn letrec_functions_are_locals_at_a_hole() {
    // In the letrec's body.
    let r = reports(
        "(def f (fn (k) (letrec ((go (fn (n) (+ n k)))) (go ?))))",
        "f",
    );
    assert_eq!(r[0].expected, "Int");
    assert_eq!(r[0].locals, locals(&[("go", "(-> Int Int)"), ("k", "Int")]));
    // In a member's own body: the members are in scope there too.
    let r = reports(
        "(def f (fn (k) (letrec ((go (fn (n) (+ n ?)))) (go k))))",
        "f",
    );
    let names: Vec<&str> = r[0].locals.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(names, vec!["n", "go", "k"]);
}

#[test]
fn a_hole_is_a_value() {
    let c = checked("(def x ?)");
    assert_eq!(c.defs[0].scheme.vars.len(), 1);
    assert_eq!(c.defs[0].holes[0].expected, "a");
}

#[test]
fn a_hole_leaving_a_non_value_open_is_the_value_restriction() {
    let forms = parse_program("(def r (ref ?))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("the hole ?1 leaves this type open; annotate the definition with its type")
    );
    // Every hole that leaves it open is named, a named one once; `?c` is a Bool, so it is not.
    let forms = parse_program("(def r (ref (if ?c ?v (if true ? ?v))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("the holes ?v, ?3 leave this type open; annotate the definition with its type")
    );
}

#[test]
fn a_let_does_not_generalize_a_named_hole() {
    // `?n` first occurs inside `g`, which the let generalizes; its other occurrence is the same
    // hole, so it cannot be Bool in one place and Int in the other.
    let forms = parse_program("(def h (fn (x) (let ((g (fn (y) ?n))) (if (g 1) ?n 0))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.mismatch", "{errs:#?}");
}

#[test]
fn a_named_hole_first_met_in_a_let_agrees_outside_it() {
    let r = reports(
        "(def h (fn (x) (let ((g (fn (y) ?n))) (if (g 1) ?n false))))",
        "h",
    );
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].label(), "?n");
    assert_eq!(r[0].expected, "Bool");
    assert_eq!(r[0].paths.len(), 2);
}

#[test]
fn anonymous_holes_in_a_let_are_still_generalized() {
    // Each `?` is its own hole: `g` is polymorphic, so both uses check.
    let r = reports(
        "(def h (fn (x) (let ((g (fn (y) ?))) (if (g 1) (g 2) 0))))",
        "h",
    );
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].expected, "c");
}

#[test]
fn holes_in_quotes_are_refused() {
    let forms = parse_program("(def q (quote (+ 1 ?)))").unwrap();
    assert_eq!(
        check_program(&test_env(), &forms).unwrap_err()[0].code,
        "type.hole_in_quote"
    );
}

#[test]
fn errors_elsewhere_are_still_reported() {
    let forms = parse_program("(def f (fn (x) (+ ? \"s\")))").unwrap();
    assert_eq!(
        check_program(&test_env(), &forms).unwrap_err()[0].code,
        "type.mismatch"
    );
}

#[test]
fn core_carries_the_hole() {
    let c = checked("(def f (fn (x) ?k))");
    let Core::Lam { body, .. } = &c.defs[0].body else {
        panic!()
    };
    assert_eq!(
        **body,
        Core::Hole {
            name: Some("k".into()),
            index: 1
        }
    );
}

#[test]
fn defs_without_holes_have_no_reports() {
    assert!(checked("(def f (fn (x) x))").defs[0].holes.is_empty());
}

#[test]
fn an_expression_reports_its_holes() {
    let d = check_expr(&test_env(), &parse_expr("(+ 1 ?)").unwrap()).unwrap();
    assert_eq!(d.holes.len(), 1);
    assert_eq!(d.holes[0].expected, "Int");
}

#[test]
fn a_polymorphic_let_local_prints_its_forall() {
    let r = reports("(def k (fn (x) (let ((id (fn (z) z))) ?)))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("id", "(forall (a) (-> a a))"), ("x", "b")])
    );
    assert_eq!(r[0].expected, "c");
}

#[test]
fn polymorphic_locals_get_distinct_letters() {
    // Each scheme's variables get letters of their own, and a row variable prints too.
    let r = reports(
        "(def k (fn (x) (let ((id (fn (z) z)) (fst (fn (y w) y)) (ap (fn (f) (f 1)))) ?)))",
        "k",
    );
    assert_eq!(
        r[0].locals,
        locals(&[
            ("ap", "(forall (a e) (-> (-> Int (! e a)) (! e a)))"),
            ("fst", "(forall (b c) (-> b c b))"),
            ("id", "(forall (d) (-> d d))"),
            ("x", "f"),
        ])
    );
    assert_eq!(r[0].expected, "g");
}

#[test]
fn a_letrec_member_is_monomorphic_in_its_own_body() {
    // At the hole, `go` is not generalized yet: its type shares `n`'s and the hole's.
    let r = reports(
        "(def k (fn (x) (letrec ((go (fn (n) ?))) (+ (go 1) 1))))",
        "k",
    );
    assert_eq!(
        r[0].locals,
        locals(&[("n", "a"), ("go", "(-> a b)"), ("x", "c")])
    );
    assert_eq!(r[0].expected, "b");
    let r = reports("(def k (fn (x) (letrec ((go (fn (n) ?m))) (go 1))))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("n", "a"), ("go", "(-> a b)"), ("x", "c")])
    );
    assert_eq!(r[0].expected, "b");
}

#[test]
fn a_polymorphic_letrec_member_in_the_letrec_body() {
    let r = reports("(def k (fn (x) (letrec ((go (fn (n) n))) ?)))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("go", "(forall (a) (-> a a))"), ("x", "b")])
    );
    assert_eq!(r[0].expected, "c");
}

#[test]
fn wildcard_parameters_are_not_locals() {
    let r = reports("(def f (fn (_ x) ?))", "f");
    assert_eq!(r[0].locals, locals(&[("x", "a")]));
}

#[test]
fn definitions_sharing_a_hole_name_are_independent() {
    let c = checked("(def f (fn (x) (+ x ?n))) (def g (fn (y) (if ?n y 0)))");
    assert_eq!(c.defs[0].holes[0].expected, "Int");
    assert_eq!(c.defs[1].holes[0].expected, "Bool");
}

#[test]
fn the_value_restriction_names_only_the_holes_that_leave_it_open() {
    // `?` is a String; the open type comes from `ref`, so the usual hint stays.
    let forms = parse_program("(def r (do (println ?) (ref (fn (z) z))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("annotate it with a concrete type, or make it a function")
    );
}

#[test]
fn a_hole_bound_by_a_let_and_the_value_restriction() {
    let forms = parse_program("(def r (let ((u ?)) (ref u)))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    // `u` is generalized, so `ref` gets a fresh instance: the hole's own variable is not the
    // open one, and the usual hint stays.
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("annotate it with a concrete type, or make it a function")
    );
}

#[test]
fn a_local_never_takes_a_skolems_name() {
    let r = reports(
        "(def f : (forall (a) (-> a a)) (fn (x) (let ((id (fn (z) z))) ?)))",
        "f",
    );
    assert_eq!(
        r[0].locals,
        locals(&[("id", "(forall (b) (-> b b))"), ("x", "a")])
    );
    assert_eq!(r[0].expected, "a");
}
