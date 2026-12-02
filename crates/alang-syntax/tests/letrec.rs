//! LR1: the `letrec` form — parsing, printing, and its refusals.

// Test helpers return `Diagnostic` by value, same as the library (see the allow in src/lib.rs).
#![allow(clippy::result_large_err)]

use alang_syntax::*;

fn ex(src: &str) -> Result<Expr, Diagnostic> {
    expr_from(&read_all(src).unwrap()[0], &AstPath::root("e"))
}

fn err(src: &str) -> (String, Option<String>, Option<String>) {
    let d = ex(src).unwrap_err();
    (d.code, d.path, d.hint)
}

fn round(src: &str) -> String {
    ex(src).unwrap().to_sexpr().to_string()
}

#[test]
fn letrec_is_reserved() {
    assert!(KEYWORDS.contains(&"letrec"));
    let ds = parse_forms("(def letrec 1)").unwrap_err();
    assert_eq!(ds[0].code, "parse.reserved_word");
    assert_eq!(err("(let ((letrec 1)) 2)").0, "parse.reserved_word");
    assert_eq!(
        err("(letrec ((letrec (fn (x) x))) 1)").0,
        "parse.reserved_word"
    );
}

#[test]
fn a_group_parses_with_and_without_annotations() {
    let e = ex("(letrec ((ev (fn (n) (if (eq n 0) true (od (- n 1))))) \
                         (od : (-> Int Bool) (fn (n) (if (eq n 0) false (ev (- n 1)))))) \
                  (ev 10))")
    .unwrap();
    let Expr::LetRec(lr) = e else { panic!("{e:?}") };
    assert_eq!(lr.binds.len(), 2);
    assert_eq!(lr.binds[0].name, "ev");
    assert!(lr.binds[0].ann.is_none());
    assert_eq!(lr.binds[1].name, "od");
    assert!(lr.binds[1].ann.is_some());
    assert!(matches!(lr.binds[1].value, Expr::Fn(..)));
    assert!(matches!(lr.body, Expr::App(..)));
}

#[test]
fn it_prints_back_as_written() {
    for src in [
        "(letrec ((f (fn (x) (f x)))) (f 1))",
        "(letrec ((f : (-> Int Int) (fn (x) (g x))) (g (fn (y) (f y)))) g)",
    ] {
        assert_eq!(round(src), src);
    }
}

#[test]
fn a_non_function_binding_is_refused() {
    let (code, path, hint) = err("(letrec ((x 1)) x)");
    assert_eq!(code, "parse.bad_letrec");
    assert_eq!(path.as_deref(), Some("e/bind[0]"));
    assert_eq!(
        hint.as_deref(),
        Some("letrec binds functions; use let for values")
    );
    let (code, path, hint) = err("(letrec ((f (the (-> Int Int) (fn (x) x)))) f)");
    assert_eq!(code, "parse.bad_letrec");
    assert_eq!(path.as_deref(), Some("e/bind[0]"));
    assert_eq!(
        hint.as_deref(),
        Some("annotate a letrec binding as (NAME : TYPE (fn …))")
    );
    let (code, path, _) = err("(letrec ((_ (fn (x) x))) 1)");
    assert_eq!(code, "parse.bad_letrec");
    assert_eq!(path.as_deref(), Some("e/bind[0]"));
    let d = ex("(letrec ((x 1)) x)").unwrap_err();
    assert!(
        d.message.starts_with("a letrec binding must be a function"),
        "{}",
        d.message
    );
}

#[test]
fn malformed_groups_are_bad_forms() {
    for src in [
        "(letrec () 1)",
        "(letrec ((f (fn (x) x))))",
        "(letrec f 1)",
        "(letrec ((f : (fn (x) x))) f)",
        "(letrec ((f (fn (x) x))) 1 2)",
        "(letrec (f) 1)",
    ] {
        assert_eq!(err(src).0, "parse.bad_form", "{src}");
    }
    let (code, path, _) = err("(letrec ((f (fn (x) x)) (f (fn (y) y))) f)");
    assert_eq!(code, "resolve.duplicate_binding");
    assert_eq!(path.as_deref(), Some("e/bind[1]"));
}

#[test]
fn paths_name_values_annotations_and_the_body() {
    // A type error inside an annotation points at bind[i]/type.
    let (code, path, _) = err("(letrec ((f : (-> 1) (fn (x) x))) f)");
    assert_ne!(code, "parse.bad_letrec");
    assert!(
        path.as_deref()
            .is_some_and(|p| p.starts_with("e/bind[0]/type")),
        "{path:?}"
    );
    // An error inside a value points under bind[i].
    let (_, path, _) = err("(letrec ((f (fn (x) (if)))) f)");
    assert!(
        path.as_deref().is_some_and(|p| p.starts_with("e/bind[0]/")),
        "{path:?}"
    );
    let (_, path, _) = err("(letrec ((f (fn (x) x))) (if))");
    assert!(
        path.as_deref().is_some_and(|p| p.starts_with("e/let-body")),
        "{path:?}"
    );
}
