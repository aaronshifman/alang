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

fn arms(d: &alang_syntax::Diagnostic) -> Option<Vec<String>> {
    match d.repair.as_deref() {
        Some(alang_syntax::Repair::AddArms(a)) => Some(a.clone()),
        Some(other) => panic!("{other:?}"),
        None => None,
    }
}

#[test]
fn a_non_exhaustive_match_repairs_with_every_missing_arm() {
    let cases: [(&str, &[&str]); 4] = [
        ("(fn (xs) (match xs ((Nil) 0)))", &["(Cons _ _)"]),
        (
            "(fn (o) (match o ((Some (Some x)) x) ((None) 0)))",
            &["(Some (None))"],
        ),
        ("(fn (b) (match b (true 1)))", &["false"]),
        ("(fn (n) (match n (0 1) (1 2)))", &["_"]),
    ];
    for (src, want) in cases {
        let d = err(src);
        assert_eq!(d.code, "type.non_exhaustive", "{src}");
        assert_eq!(
            arms(&d),
            Some(want.iter().map(|s| s.to_string()).collect()),
            "{src}"
        );
    }
    let d = err("(fn (p) (match p ((Pair (None) (Nil)) 0)))");
    let a = arms(&d).expect("a repair");
    assert_eq!(a, ["(Pair (Some _) _)", "(Pair (None) (Cons _ _))"]);
    // The arms together cover the rest: adding them gives an exhaustive match.
    let whole = format!(
        "(fn (p) (match p ((Pair (None) (Nil)) 0) {}))",
        a.iter().map(|p| format!("({p} 0)")).collect::<String>()
    );
    ok(&whole);
}

/// An env with one type of `n` nullary constructors `C0`..`Cn-1`.
fn wide(n: usize) -> Env {
    let ctors: String = (0..n).map(|i| format!(" (C{i})")).collect();
    let TopLevel::Data(d) = parse_program(&format!("(data W{ctors})"))
        .unwrap()
        .remove(0)
    else {
        unreachable!()
    };
    let mut env = Env::new();
    assert!(check_data_batch(&mut env, &[d]).is_empty());
    env
}

#[test]
fn the_repair_adds_at_most_16_arms() {
    let src = "(fn (w) (match w ((C0) 0)))";
    let d = check_expr(&wide(17), &parse_expr(src).unwrap())
        .unwrap_err()
        .remove(0);
    let a = arms(&d).expect("16 arms fit");
    assert_eq!(a.len(), 16);
    assert_eq!((a[0].as_str(), a[15].as_str()), ("(C1)", "(C16)"));
    let d = check_expr(&wide(18), &parse_expr(src).unwrap())
        .unwrap_err()
        .remove(0);
    assert_eq!(d.code, "type.non_exhaustive");
    assert_eq!(arms(&d), None);
}
