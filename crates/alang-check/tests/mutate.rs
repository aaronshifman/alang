use alang_check::mutate::{Mutant, mutants};
use alang_store::Codebase;
use alang_syntax::{DefDecl, TopLevel, parse_program};
use alang_types::Env;

/// The checker environment after defining `src`, and its last definition.
fn setup(src: &str) -> (Env, DefDecl) {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    let def = parse_program(src)
        .unwrap()
        .into_iter()
        .rev()
        .find_map(|f| match f {
            TopLevel::Def(d) => Some(d),
            TopLevel::Data(_) => None,
        })
        .unwrap();
    (c.env().unwrap(), def)
}

fn lines(ms: &[Mutant]) -> Vec<String> {
    ms.iter()
        .map(|m| format!("{} {} {}", m.operator, m.path, m.to))
        .collect()
}

const MAX: &str = "4611686018427387903";
const MIN: &str = "-4611686018427387904";

#[test]
fn literal_if_and_comparison_operators_in_order() {
    let (env, d) = setup("(def f (fn (x) (if (< x 3) 1 2)))");
    let ms = mutants(&env, &d);
    let want: Vec<String> = [
        "if.swap f/body/fn-body (if (< x 3) 2 1)",
        "if.const f/body/fn-body (if true 1 2)",
        "if.const f/body/fn-body (if false 1 2)",
        "not.insert f/body/fn-body (if (not (< x 3)) 1 2)",
        "cmp.swap f/body/fn-body/cond (<= x 3)",
        "app.swap f/body/fn-body/cond (< 3 x)",
        "lit.int f/body/fn-body/cond/arg[1] 0",
        "lit.int f/body/fn-body/cond/arg[1] 4",
        "lit.int f/body/fn-body/cond/arg[1] 2",
        &format!("lit.int f/body/fn-body/cond/arg[1] {MAX}"),
        &format!("lit.int f/body/fn-body/cond/arg[1] {MIN}"),
        "lit.int f/body/fn-body/then 0",
        "lit.int f/body/fn-body/then 2",
        &format!("lit.int f/body/fn-body/then {MAX}"),
        &format!("lit.int f/body/fn-body/then {MIN}"),
        "lit.int f/body/fn-body/else 0",
        "lit.int f/body/fn-body/else 3",
        "lit.int f/body/fn-body/else 1",
        &format!("lit.int f/body/fn-body/else {MAX}"),
        &format!("lit.int f/body/fn-body/else {MIN}"),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    assert_eq!(lines(&ms), want);
    assert_eq!(
        TopLevel::Def(ms[0].def.clone()).to_sexpr().to_string(),
        "(def f (fn (x) (if (< x 3) 2 1)))"
    );
    assert_eq!(ms[0].from, "(if (< x 3) 1 2)");
}

#[test]
fn match_constructor_and_variable_operators() {
    let (env, d) = setup(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (def g (fn (xs y) (match xs ((Nil) (Nil)) ((Cons x r) (Cons y r)))))",
    );
    let want: Vec<String> = [
        "arm.body g/body/fn-body (match xs ((Nil) (Cons y r)) ((Cons x r) (Cons y r)))",
        "arm.body g/body/fn-body (match xs ((Nil) (Nil)) ((Cons x r) (Nil)))",
        "var.replace g/body/fn-body/scrutinee y",
        "ctor.nullary g/body/fn-body/arm[1]/rhs (Nil)",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] xs",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] x",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] r",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] xs",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] y",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] x",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    assert_eq!(lines(&mutants(&env, &d)), want);
}

#[test]
fn boolean_string_arithmetic_and_not_operators() {
    let (env, d) = setup("(def h (fn (a b) (if (not (eq a b)) (+ a b) (- a b))))");
    let ls = lines(&mutants(&env, &d));
    for want in [
        "not.drop h/body/fn-body/cond (eq a b)",
        "arith.swap h/body/fn-body/then (- a b)",
        "arith.swap h/body/fn-body/else (+ a b)",
    ] {
        assert!(ls.contains(&want.to_string()), "{want} not in {ls:#?}");
    }
    // An `if` whose condition is already a `not` gets no `not.insert`.
    assert!(!ls.iter().any(|l| l.starts_with("not.insert")), "{ls:#?}");
    let (env, d) = setup("(def s (fn (b) (if b \"x\" \"\")))");
    let ls = lines(&mutants(&env, &d));
    assert!(
        ls.contains(&"lit.string s/body/fn-body/then \"\"".to_string()),
        "{ls:#?}"
    );
    assert!(
        !ls.iter()
            .any(|l| l.starts_with("lit.string s/body/fn-body/else"))
    );
    let (env, d) = setup("(def t true)");
    assert_eq!(lines(&mutants(&env, &d)), ["lit.bool t/body false"]);
}

#[test]
fn quoted_code_is_not_mutated() {
    let (env, d) = setup("(def q (quote (+ 1 2)))");
    assert!(mutants(&env, &d).is_empty());
}
