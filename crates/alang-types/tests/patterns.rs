#![allow(clippy::result_large_err)]

use alang_syntax::{DataDecl, Lit, TopLevel, parse_expr, parse_program};
use alang_types::*;

const DATA: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
                    (data (Option a) (None) (Some a))\n\
                    (data (Pair a b) (Pair a b))";

fn env() -> Env {
    let decls: Vec<DataDecl> = parse_program(DATA)
        .unwrap()
        .into_iter()
        .map(|t| match t {
            TopLevel::Data(d) => d,
            TopLevel::Def(_) => unreachable!(),
        })
        .collect();
    let mut env = Env::new();
    assert!(check_data_batch(&mut env, &decls).is_empty());
    env
}

fn ty(src: &str) -> String {
    let d =
        check_expr(&env(), &parse_expr(src).unwrap()).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    type_text(&d.scheme.to_surface())
}

fn err(src: &str) -> (String, String) {
    let ds = check_expr(&env(), &parse_expr(src).unwrap()).expect_err(src);
    (ds[0].code.clone(), ds[0].path.clone().unwrap_or_default())
}

#[test]
fn match_types() {
    assert_eq!(
        ty("(fn (xs) (match xs ((Nil) 0) ((Cons _ r) 1)))"),
        "(forall (a) (-> (List a) Int))"
    );
    assert_eq!(
        ty("(fn (o) (match o ((None) 0) ((Some n) (+ n 1))))"),
        "(-> (Option Int) Int)"
    );
    assert_eq!(
        ty("(fn (n) (match n (0 \"zero\") (_ \"other\")))"),
        "(-> Int String)"
    );
    assert_eq!(ty("(fn (b) (match b (true 1) (false 0)))"), "(-> Bool Int)");
    assert_eq!(
        ty("(fn (xs) (match xs ((Cons (Some x) _) x) (_ 0)))"),
        "(-> (List (Option Int)) Int)"
    );
    assert_eq!(
        ty("(fn (p) (match p ((Pair x y) (Pair y x))))"),
        "(forall (a b) (-> (Pair a b) (Pair b a)))"
    );
}

#[test]
fn pattern_variables_are_scoped_to_their_arm() {
    assert_eq!(
        err("(fn (o) (match o ((Some n) n) ((None) n)))").0,
        "resolve.unknown_var"
    );
}

#[test]
fn pattern_errors_have_codes_and_paths() {
    let cases = [
        (
            "(fn (xs) (match xs ((Cons x x) x) (_ 0)))",
            "resolve.duplicate_binding",
            "expr/fn-body/arm[0]/pat/field[1]",
        ),
        (
            "(fn (xs) (match xs ((Cons 1) 0) (_ 1)))",
            "type.ctor_arity",
            "expr/fn-body/arm[0]/pat",
        ),
        (
            "(fn (xs) (match xs ((Cons 1 _) 0) ((Some 2) 1) (_ 2)))",
            "type.mismatch",
            "expr/fn-body/arm[1]/pat",
        ),
        (
            "(match 1 ((Nope) 0) (_ 1))",
            "resolve.unknown_ctor",
            "expr/arm[0]/pat",
        ),
        (
            "(match 1 (\"s\" 0) (_ 1))",
            "type.mismatch",
            "expr/arm[0]/pat",
        ),
        (
            "(fn (o) (match o ((None) 0) ((Some n) true)))",
            "type.mismatch",
            "expr/fn-body/arm[1]/rhs",
        ),
    ];
    for (src, code, path) in cases {
        assert_eq!(err(src), (code.to_string(), path.to_string()), "{src}");
    }
}

#[test]
fn match_core_shape() {
    let core = check_expr(
        &env(),
        &parse_expr("(fn (o) (match o ((Some n) n) (_ 0)))").unwrap(),
    )
    .unwrap()
    .body;
    let opt_int = Ty::app("Option", vec![Ty::int()]);
    assert_eq!(
        core,
        Core::Lam {
            param: 0,
            param_ty: opt_int.clone(),
            body: Box::new(Core::Match {
                scrut: Box::new(Core::Local {
                    id: 0,
                    inst: vec![]
                }),
                scrut_ty: opt_int,
                arms: vec![
                    CoreArm {
                        pat: CPat::Ctor {
                            name: "Some".into(),
                            type_name: "Option".into(),
                            index: 1,
                            fields: vec![CPat::Bind(1)],
                        },
                        body: Core::Local {
                            id: 1,
                            inst: vec![]
                        },
                    },
                    CoreArm {
                        pat: CPat::Wild,
                        body: Core::Lit(Lit::Int(0))
                    },
                ],
            }),
        }
    );
}
