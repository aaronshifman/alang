#![allow(clippy::result_large_err)]

use alang_syntax::{AstPath, parse_program, parse_type};
use alang_types::*;

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

fn run(src: &str) -> Result<Checked, Vec<(String, String)>> {
    check_program(&Env::new(), &parse_program(src).unwrap()).map_err(|ds| {
        let mut v: Vec<(String, String)> = ds
            .into_iter()
            .map(|d| (d.code, d.path.unwrap_or_default()))
            .collect();
        v.sort();
        v
    })
}

fn types(src: &str) -> Vec<(String, String)> {
    run(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn errors(src: &str) -> Vec<(String, String)> {
    run(src)
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn row_annotations_check_and_print() {
    assert_eq!(
        types(
            "(def f : (-> Int (! [] Int)) (fn (x) x))\n\
             (def g : (-> Int (! [io] Int)) (fn (x) x))\n\
             (def h : (forall (e) (-> (-> Int (! e Int)) (! e Int))) (fn (k) (k 1)))"
        ),
        pairs(&[
            ("f", "(-> Int Int)"),
            ("g", "(-> Int (! [io] Int))"),
            ("h", "(forall (e) (-> (-> Int (! e Int)) (! e Int)))"),
        ])
    );
}

#[test]
fn malformed_row_annotations_are_reported_where_they_are_written() {
    assert_eq!(
        errors("(def f : (forall (e) (-> e (! e Int))) (fn (x) 1))"),
        pairs(&[("type.kind_mismatch", "f/type/var[0]")])
    );
    assert_eq!(
        errors("(def f : (-> Int (! [pure] Int)) (fn (x) x))"),
        pairs(&[("type.unknown_effect", "f/type/result/row")])
    );
    assert_eq!(
        errors("(def f : (-> Int (! e Int)) (fn (x) x))"),
        pairs(&[("type.unbound_type_var", "f/type/result/row")])
    );
    assert_eq!(
        errors("(def f : (forall (e) (-> Int Int)) (fn (x) x))"),
        pairs(&[("type.unused_type_var", "f/type/var[0]")])
    );
    assert_eq!(
        errors("(def f : (Option (! [] Int)) (None))"),
        pairs(&[("type.misplaced_effect", "f/type/arg[0]")])
    );
    assert_eq!(
        errors("(def x : (forall (e) (-> Int (! e Int))) ((fn (z) z) (fn (y) y)))"),
        pairs(&[("type.value_restriction", "x/type")])
    );
}

#[test]
fn exact_printing_round_trips_through_annotations() {
    let src = format!(
        "{LIST}(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))\n\
         (def k : (-> Int (! [io] (-> Int (! [] Int)))) (fn (x y) y))\n\
         (def id (fn (x) x))"
    );
    let checked = run(&src).unwrap();
    for d in &checked.defs {
        let text = type_text(&d.scheme.to_surface_exact());
        let back = annotation_scheme(
            &checked.env,
            &parse_type(&text).unwrap(),
            &AstPath::root("t"),
        )
        .unwrap();
        assert_eq!(back.ty, d.scheme.ty, "{text}");
        assert_eq!(
            (back.rows, back.vars.len()),
            (d.scheme.rows, d.scheme.vars.len()),
            "{text}"
        );
    }
}

#[test]
fn a_hole_in_an_annotation_constrains_nothing() {
    // (-> Int Int) leaves the row open: the definition keeps whatever it infers.
    assert_eq!(
        types("(def f : (-> Int Int) (fn (x) x))"),
        pairs(&[("f", "(-> Int Int)")])
    );
    let checked = run("(def f : (-> Int Int) (fn (x) x))").unwrap();
    assert_eq!(checked.defs[0].scheme.rows, 1, "the hole is quantified");
}

#[test]
fn the_annotations_see_scoped_row_variables() {
    assert_eq!(
        types(
            "(def h : (forall (e) (-> (-> Int (! e Int)) (! e Int))) \
               (fn (k) ((the (-> Int (! e Int)) k) 1)))"
        )
        .len(),
        1
    );
}
