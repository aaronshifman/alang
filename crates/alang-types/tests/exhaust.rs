#![allow(clippy::result_large_err)]

use alang_syntax::{DataDecl, TopLevel, parse_expr, parse_program};
use alang_types::*;

const DATA: &str = "(data (List a) (Nil) (Cons a (List a)))";

fn env() -> Env {
    let decls: Vec<DataDecl> = parse_program(DATA)
        .unwrap()
        .into_iter()
        .map(|t| match t {
            TopLevel::Data(d) => d,
            TopLevel::Def(_) | TopLevel::Effect(_) => unreachable!(),
        })
        .collect();
    let mut env = Env::new();
    assert!(check_data_batch(&mut env, &decls).is_empty());
    env
}

fn ok(src: &str) {
    if let Err(d) = check_expr(&env(), &parse_expr(src).unwrap()) {
        panic!("{src}: {d:?}");
    }
}

fn err(src: &str) -> alang_syntax::Diagnostic {
    check_expr(&env(), &parse_expr(src).unwrap())
        .expect_err(src)
        .remove(0)
}

#[test]
fn exhaustive_matches_pass() {
    ok("(fn (xs) (match xs ((Nil) 0) ((Cons _ _) 1)))");
    ok("(fn (b) (match b (true 1) (false 0)))");
    ok("(fn (u) (match u (unit 1)))");
    ok("(fn (n) (match n (0 1) (_ 2)))");
    ok("(fn (b) (match b (#x\"00\" 1) (_ 2)))");
    ok(
        "(fn (p) (match p ((Pair (None) _) 0) ((Pair (Some _) (Nil)) 1) ((Pair (Some _) (Cons _ _)) 2)))",
    );
    ok("(fn (x) (match x (y y)))");
}

#[test]
fn missing_cases_report_a_witness() {
    let cases = [
        ("(fn (xs) (match xs ((Nil) 0)))", "(Cons _ _)"),
        (
            "(fn (o) (match o ((Some (Some x)) x) ((None) 0)))",
            "(Some (None))",
        ),
        ("(fn (b) (match b (true 1)))", "false"),
        ("(fn (n) (match n (0 1) (1 2)))", "_"),
        ("(fn (s) (match s (\"a\" 1)))", "_"),
        ("(fn (c) (match c (#\\a 0)))", "_"),
        ("(fn (b) (match b (#x\"00\" 1)))", "_"),
        ("(fn (b) (match b (#x\"\" 1) (#x\"00\" 2)))", "_"),
        (
            "(fn (p) (match p ((Pair (None) _) 0) ((Pair _ (Nil)) 1)))",
            "(Pair (Some _) (Cons _ _))",
        ),
    ];
    for (src, witness) in cases {
        let d = err(src);
        assert_eq!(d.code, "type.non_exhaustive", "{src}");
        assert_eq!(d.path.as_deref(), Some("expr/fn-body"), "{src}");
        assert!(d.message.contains(witness), "{src}: {}", d.message);
        assert_eq!(
            d.hint,
            Some(format!("add an arm for {witness}, or a final `_` arm")),
            "{src}"
        );
    }
}

#[test]
fn redundant_arms_are_errors() {
    let cases = [
        ("(fn (u) (match u (unit 0) (_ 1)))", "expr/fn-body/arm[1]"),
        (
            "(fn (xs) (match xs (_ 0) ((Nil) 1)))",
            "expr/fn-body/arm[1]",
        ),
        (
            "(fn (b) (match b (true 1) (false 0) (_ 2)))",
            "expr/fn-body/arm[2]",
        ),
        (
            "(fn (o) (match o ((Some _) 0) ((None) 1) ((Some 3) 2)))",
            "expr/fn-body/arm[2]",
        ),
    ];
    for (src, path) in cases {
        let d = err(src);
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            ("type.redundant_arm", Some(path)),
            "{src}"
        );
    }
}
