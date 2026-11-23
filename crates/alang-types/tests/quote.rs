#![allow(clippy::result_large_err)]

use alang_syntax::{Lit, parse_expr, parse_program};
use alang_types::*;

fn ty(src: &str) -> String {
    let d = check_expr(&Env::new(), &parse_expr(src).unwrap())
        .unwrap_or_else(|d| panic!("{src}: {d:?}"));
    type_text(&d.scheme.to_surface())
}

fn err(src: &str) -> (String, String) {
    let ds = check_expr(&Env::new(), &parse_expr(src).unwrap()).expect_err(src);
    (ds[0].code.clone(), ds[0].path.clone().unwrap_or_default())
}

#[test]
fn quote_types() {
    assert_eq!(ty("(quote (+ 1 2))"), "(Code Int)");
    assert_eq!(ty("(quote (fn (x) x))"), "(forall (a) (Code (-> a a)))");
    assert_eq!(ty("(quote (fn (x) (+ x 1)))"), "(Code (-> Int Int))");
    assert_eq!(
        ty("(fn (c) (quote (+ (splice c) 1)))"),
        "(-> (Code Int) (Code Int))"
    );
    assert_eq!(ty("(the (Code Int) (quote 1))"), "(Code Int)");
}

#[test]
fn stage_errors() {
    let cases = [
        (
            "(fn (x) (quote x))",
            "type.stage_mismatch",
            "expr/fn-body/quoted",
        ),
        ("(splice 1)", "type.splice_outside_quote", "expr"),
        ("(quote (splice 1))", "type.mismatch", "expr/quoted/spliced"),
        (
            "(fn (c) (quote (splice (splice c))))",
            "type.splice_outside_quote",
            "expr/fn-body/quoted/spliced",
        ),
    ];
    for (src, code, path) in cases {
        assert_eq!(err(src), (code.to_string(), path.to_string()), "{src}");
    }
}

#[test]
fn quote_core() {
    let d = check_expr(&Env::new(), &parse_expr("(quote 1)").unwrap()).unwrap();
    assert_eq!(d.body, Core::Quote(Box::new(Core::Lit(Lit::Int(1)))));
}

#[test]
fn top_level_splices_run_at_build_time() {
    let checked = check_program(
        &Env::new(),
        &parse_program(
            "(def two (quote (+ 1 1)))\n(def four (splice (quote (+ (splice two) (splice two)))))",
        )
        .unwrap(),
    )
    .unwrap();
    let types: Vec<String> = checked
        .defs
        .iter()
        .map(|d| type_text(&d.scheme.to_surface()))
        .collect();
    assert_eq!(types, ["(Code Int)", "Int"]);
    assert!(matches!(checked.defs[1].body, Core::Splice(_)));
}

#[test]
fn splices_elsewhere_at_top_level_are_errors() {
    let ds = check_program(
        &Env::new(),
        &parse_program("(def two (quote 2))\n(def bad (+ 1 (splice two)))").unwrap(),
    )
    .unwrap_err();
    assert_eq!(
        (ds[0].code.as_str(), ds[0].path.as_deref()),
        ("type.splice_outside_quote", Some("bad/body/arg[1]"))
    );
}
