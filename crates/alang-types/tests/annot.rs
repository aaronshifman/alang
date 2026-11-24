#![allow(clippy::result_large_err)]

use alang_syntax::{AstPath, Diagnostic, parse_type};
use alang_types::*;

fn scheme(src: &str) -> Result<Scheme, Diagnostic> {
    annotation_scheme(
        &Env::new(),
        &parse_type(src).unwrap(),
        &AstPath::root("f").ty(),
    )
}

/// An arrow whose row is the hole `RowGen(j)`.
fn hole_fun(a: Ty, j: u32, r: Ty) -> Ty {
    Ty::arrow(a, Ty::open_row(Labels::EMPTY, Ty::RowGen(j)), r)
}

fn text(src: &str) -> String {
    type_text(&scheme(src).unwrap().to_surface())
}

#[test]
fn converts_and_canonicalizes_annotations() {
    assert_eq!(text("Int"), "Int");
    assert_eq!(text("(-> Int Bool Char)"), "(-> Int Bool Char)");
    assert_eq!(text("(-> Int (-> Bool Char))"), "(-> Int Bool Char)");
    assert_eq!(text("(-> Int)"), "(-> Unit Int)");
    assert_eq!(
        text("(forall (a) (-> a (Array a)))"),
        "(forall (a) (-> a (Array a)))"
    );
    assert_eq!(
        text("(forall (a) (forall (b) (-> a b a)))"),
        "(forall (a b) (-> a b a))"
    );
}

#[test]
fn quantified_variables_are_gen_in_order() {
    let s = scheme("(forall (k v) (-> k v))").unwrap();
    // The arrow is written without `!`: its row is a hole, quantified as `RowGen(0)`.
    assert_eq!(s.ty, hole_fun(Ty::Gen(0), 0, Ty::Gen(1)));
    assert_eq!(s.rows, 1);
    assert_eq!(
        s.vars.iter().map(|v| v.name.as_str()).collect::<Vec<_>>(),
        ["k", "v"]
    );
    assert!(s.vars.iter().all(|v| !v.first_order));
}

#[test]
fn annotation_errors_have_codes_and_paths() {
    let cases = [
        (
            "(forall (a a) a)",
            "resolve.duplicate_type_var",
            "f/type/var[1]",
        ),
        (
            "(forall (a) (forall (a) a))",
            "resolve.duplicate_type_var",
            "f/type/body/var[0]",
        ),
        (
            "(-> (forall (a) a) Int)",
            "type.higher_rank",
            "f/type/arg[0]",
        ),
        (
            "(-> Int (forall (a) a))",
            "type.higher_rank",
            "f/type/result",
        ),
        ("(List Int)", "resolve.unknown_type", "f/type"),
        ("(-> b Int)", "type.unbound_type_var", "f/type/arg[0]"),
        (
            "(forall (a) (-> a c))",
            "type.unbound_type_var",
            "f/type/body/result",
        ),
        (
            "(forall (a z) (-> a a))",
            "type.unused_type_var",
            "f/type/var[1]",
        ),
        ("(Ref Int Int)", "type.kind_mismatch", "f/type"),
        ("(Array Array)", "type.kind_mismatch", "f/type/arg[0]"),
    ];
    for (src, code, path) in cases {
        let d = scheme(src).unwrap_err();
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            (code, Some(path)),
            "for {src}"
        );
    }
}

#[test]
fn unknown_types_suggest_close_names() {
    let d = scheme("Strng").unwrap_err();
    assert_eq!(d.hint.as_deref(), Some("did you mean `String`?"));
    assert_eq!(scheme("Zzzzzz").unwrap_err().hint, None);
}

#[test]
fn suggest_respects_distance_and_length() {
    assert_eq!(suggest("lenght", ["length", "list"]), Some("length"));
    assert_eq!(suggest("x", ["y"]), None);
    assert_eq!(suggest("abc", ["xyz"]), None);
}

#[test]
fn quantifiers_are_normalized_to_first_occurrence_order() {
    assert_eq!(
        text("(forall (b a) (-> a b a))"),
        "(forall (a b) (-> a b a))"
    );
    let s = scheme("(forall (b a) (-> a b a))").unwrap();
    assert_eq!(
        s.ty,
        hole_fun(Ty::Gen(0), 0, hole_fun(Ty::Gen(1), 1, Ty::Gen(0)))
    );
    assert_eq!(
        s.vars.iter().map(|v| v.name.as_str()).collect::<Vec<_>>(),
        ["a", "b"]
    );
    let d = scheme("(forall (a z) (-> a a))").unwrap_err();
    assert_eq!(d.hint.as_deref(), Some("remove it from the forall"));
    assert!(d.message.contains("`z` is declared but never used"));
}
