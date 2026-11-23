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

const LIT_BOOL: &str =
    "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))))\n";

fn program_errs(src: &str) -> Vec<(String, String)> {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .unwrap_err()
        .into_iter()
        .map(|d| (d.code, d.path.unwrap_or_default()))
        .collect()
}

#[test]
fn splices_cannot_use_refinements_from_a_later_stage() {
    // `t := Int` holds only when the quoted code runs, but the splice runs when it is built.
    assert_eq!(
        program_errs(&format!(
            "{LIT_BOOL}(def bad : (forall (t) (-> t (Code (-> (Expr t) Int)))) (fn (x) (quote \
             (the (-> (Expr t) Int) (fn (e) (match e ((Lit n) (splice (let ((y (+ x 1))) (quote n)))) \
             ((BoolE b) 0)))))))"
        )),
        [(
            "type.splice_under_refinement".to_string(),
            "bad/body/fn-body/quoted/expr/fn-body/arm[0]/rhs".to_string()
        )]
    );
}

#[test]
fn splices_can_use_refinements_from_their_own_stage() {
    let checked = check_program(
        &Env::new(),
        &parse_program(&format!(
            "{LIT_BOOL}(def ok : (forall (t) (-> (Expr t) t (Code Int))) (fn (e x) (match e \
             ((Lit n) (quote (splice (if (eq (+ x 1) 0) (quote 1) (quote 2))))) ((BoolE b) (quote 0)))))"
        ))
        .unwrap(),
    )
    .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert_eq!(
        type_text(&checked.defs[0].scheme.to_surface()),
        "(forall (t) (-> (Expr t) t (Code Int)))"
    );
}

const EXPR: &str = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
                    (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
                    (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))\n";

#[test]
fn quote_checks_against_an_expected_code_type() {
    let checked = check_program(
        &Env::new(),
        &parse_program(&format!(
            "{EXPR}(def q : (Code (-> (Expr Int) Int)) (quote (fn (e) (match e ((Lit n) n) \
             ((Add _ _) 0) ((If _ _ _) 0)))))"
        ))
        .unwrap(),
    )
    .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert_eq!(
        type_text(&checked.defs[0].scheme.to_surface()),
        "(Code (-> (Expr Int) Int))"
    );
}

#[test]
fn stage_mismatch_messages_say_which_way_the_binding_crosses() {
    let outer =
        &check_expr(&Env::new(), &parse_expr("(fn (x) (quote x))").unwrap()).unwrap_err()[0];
    assert_eq!(outer.code, "type.stage_mismatch");
    assert_eq!(
        outer.message,
        "`x` is bound outside this quote, so it cannot be used inside it"
    );
    let inner = &check_expr(
        &Env::new(),
        &parse_expr("(quote (fn (x) (splice x)))").unwrap(),
    )
    .unwrap_err()[0];
    assert_eq!(
        (inner.code.as_str(), inner.path.as_deref()),
        ("type.stage_mismatch", Some("expr/quoted/fn-body/spliced"))
    );
    assert_eq!(
        inner.message,
        "`x` is bound inside the quote, so it cannot be used by a splice, which runs when the \
         quote is built"
    );
}

#[test]
fn splice_outside_quote_hint_mentions_annotated_definitions() {
    let d = &check_expr(&Env::new(), &parse_expr("(splice 1)").unwrap()).unwrap_err()[0];
    let hint = d.hint.clone().unwrap_or_default();
    assert!(hint.contains("(def x : TYPE (splice ...))"), "{hint}");
}
