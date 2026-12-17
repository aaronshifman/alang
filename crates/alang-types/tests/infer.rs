#![allow(clippy::result_large_err)]

use alang_syntax::{DataDecl, Lit, TopLevel, parse_expr, parse_program};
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

fn check(src: &str) -> (Core, Scheme) {
    let d =
        check_expr(&env(), &parse_expr(src).unwrap()).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    (d.body, d.scheme)
}

fn ty(src: &str) -> String {
    type_text(&check(src).1.to_surface())
}

fn err(src: &str) -> (String, String) {
    let ds = check_expr(&env(), &parse_expr(src).unwrap()).expect_err(src);
    (ds[0].code.clone(), ds[0].path.clone().unwrap_or_default())
}

#[test]
fn literals() {
    for (src, t) in [
        ("1", "Int"),
        ("2.5", "Float"),
        ("\"s\"", "String"),
        ("#\\a", "Char"),
        ("true", "Bool"),
        ("unit", "Unit"),
    ] {
        assert_eq!(ty(src), t, "{src}");
    }
}

#[test]
fn application_is_curried() {
    assert_eq!(ty("(+ 1 2)"), "Int");
    assert_eq!(ty("(+ 1)"), "(-> Int Int)");
    assert_eq!(ty("+"), "(-> Int Int Int)");
    assert_eq!(ty("((fn (x) (fn (y) (+ x y))) 1 2)"), "Int");
}

#[test]
fn functions_generalize() {
    assert_eq!(ty("(fn (x) x)"), "(forall (a) (-> a a))");
    assert_eq!(ty("(fn (x y) x)"), "(forall (a b) (-> a b a))");
    assert_eq!(
        ty("(fn (f x) (f (f x)))"),
        "(forall (a e) (-> (-> a (! e a)) a (! e a)))"
    );
}

#[test]
fn zero_argument_functions_take_unit() {
    assert_eq!(ty("(fn () 1)"), "(-> Unit Int)");
    assert_eq!(ty("((fn () 1))"), "Int");
}

#[test]
fn if_the_and_constructors() {
    assert_eq!(ty("(if true 1 2)"), "Int");
    assert_eq!(ty("(the Int 1)"), "Int");
    assert_eq!(ty("(Cons 1 (Nil))"), "(List Int)");
    assert_eq!(ty("(Nil)"), "(forall (a) (List a))");
    assert_eq!(ty("(Some (Some true))"), "(Option (Option Bool))");
}

#[test]
fn let_polymorphism_and_the_value_restriction() {
    assert_eq!(ty("(let ((id (fn (x) x))) (if (id true) (id 1) 2))"), "Int");
    assert_eq!(
        ty("(let ((n (Nil))) (let ((a (Cons 1 n))) (Cons true n)))"),
        "(List Bool)"
    );
    // `(ref (Nil))` is not a value, so `r` stays monomorphic.
    assert_eq!(
        err(
            "(let ((r (ref (Nil)))) (if true (ref-set! (Cons 1 (Nil)) r) (ref-set! (Cons true (Nil)) r)))"
        ),
        ("type.mismatch".into(), "expr/let-body/else/arg[1]".into())
    );
    // `_` binders sequence effects.
    assert_eq!(ty("(let ((_ (print \"hi\"))) 1)"), "Int");
}

#[test]
fn structural_builtins_record_first_order() {
    let (_, s) = check("(fn (x y) (eq x y))");
    assert_eq!(type_text(&s.to_surface()), "(forall (a) (-> a a Bool))");
    assert!(s.vars[0].first_order);
    let (_, s) = check("(fn (x) x)");
    assert!(!s.vars[0].first_order);
}

#[test]
fn inference_errors_have_codes_and_paths() {
    let cases = [
        ("(+ 1 true)", "type.mismatch", "expr/arg[1]"),
        ("(if 1 2 3)", "type.mismatch", "expr/cond"),
        ("(if true 1 \"s\")", "type.mismatch", "expr/else"),
        ("(1 2)", "type.not_a_function", "expr/arg[0]"),
        ("(+ 1 2 3)", "type.arity", "expr/arg[2]"),
        ("y", "resolve.unknown_var", "expr"),
        ("(Cons 1)", "type.ctor_arity", "expr"),
        ("(Conss 1 (Nil))", "resolve.unknown_ctor", "expr"),
        ("(fn (x x) x)", "resolve.duplicate_binding", "expr/param[1]"),
        (
            "(fn (x) (x x))",
            "type.infinite_type",
            "expr/fn-body/arg[0]",
        ),
        (
            "(eq (fn (x) x) (fn (x) x))",
            "type.not_first_order",
            "expr/arg[0]",
        ),
        ("(the (forall (a) a) 1)", "type.higher_rank", "expr/ann"),
        ("(the a 1)", "type.unbound_type_var", "expr/ann"),
        ("(splice 1)", "type.splice_outside_quote", "expr"),
    ];
    for (src, code, path) in cases {
        assert_eq!(err(src), (code.to_string(), path.to_string()), "{src}");
    }
}

#[test]
fn diagnostics_carry_expected_actual_and_hints() {
    let ds = check_expr(&env(), &parse_expr("(+ 1 true)").unwrap()).unwrap_err();
    assert_eq!(ds[0].expected.as_deref(), Some("Int"));
    assert_eq!(ds[0].actual.as_deref(), Some("Bool"));
    let ds = check_expr(&env(), &parse_expr("(fn (lenght) lengt)").unwrap()).unwrap_err();
    assert_eq!(ds[0].hint.as_deref(), Some("did you mean `lenght`?"));
    let ds = check_expr(&env(), &parse_expr("(Conss 1 (Nil))").unwrap()).unwrap_err();
    assert_eq!(ds[0].hint.as_deref(), Some("did you mean `Cons`?"));
}

#[test]
fn core_shapes() {
    assert_eq!(
        check("(+ 1 2)").0,
        Core::App(
            Box::new(Core::App(
                Box::new(Core::Builtin {
                    name: "+".into(),
                    inst: vec![]
                }),
                Box::new(Core::Lit(Lit::Int(1)))
            )),
            Box::new(Core::Lit(Lit::Int(2)))
        )
    );
    assert_eq!(
        check("(fn (x) x)").0,
        Core::Lam {
            param: 0,
            param_ty: Ty::Gen(0),
            body: Box::new(Core::Local {
                id: 0,
                inst: vec![]
            })
        }
    );
    assert_eq!(
        check("(let ((id (fn (x) x))) (id 1))").0,
        Core::Let {
            id: 1,
            tparams: vec![Ty::Gen(0)],
            value: Box::new(Core::Lam {
                param: 0,
                param_ty: Ty::Gen(0),
                body: Box::new(Core::Local {
                    id: 0,
                    inst: vec![]
                })
            }),
            body: Box::new(Core::App(
                Box::new(Core::Local {
                    id: 1,
                    inst: vec![Ty::int()]
                }),
                Box::new(Core::Lit(Lit::Int(1)))
            )),
        }
    );
    assert_eq!(
        check("(Cons 1 (Nil))").0,
        Core::Ctor {
            name: "Cons".into(),
            type_name: "List".into(),
            index: 1,
            inst: vec![Ty::int()],
            args: vec![
                Core::Lit(Lit::Int(1)),
                Core::Ctor {
                    name: "Nil".into(),
                    type_name: "List".into(),
                    index: 0,
                    inst: vec![Ty::int()],
                    args: vec![]
                },
            ],
        }
    );
}

#[test]
fn non_generalized_let_bindings_do_not_leak_levels() {
    assert_eq!(
        err(
            "(let ((r (ref (Nil))) (s r)) (let ((_ (ref-set! (Cons 1 (Nil)) s))) (the (List String) (ref-get s))))"
        ),
        ("type.mismatch".into(), "expr/let-body/let-body/expr".into())
    );
    assert_eq!(
        err("(let ((p ((fn (x) x) (fn (y) y))) (q p)) (let ((_ (q 1))) (q true)))").0,
        "type.mismatch"
    );
    assert_eq!(
        err("(fn (x) (let ((y x)) (let ((_ (+ y 1))) (not y))))").0,
        "type.mismatch"
    );
}

#[test]
fn check_expr_exposes_definition_wide_tyvars() {
    let d = check_expr(
        &env(),
        &parse_expr("(let ((id (fn (x) x))) (id 1))").unwrap(),
    )
    .unwrap();
    assert_eq!(d.name, "expr");
    assert!(d.scheme.vars.is_empty());
    assert_eq!(d.tyvars.len(), 1);
}

/// DX1 §2 (OPEN-4, OPEN-5): words from other languages get alang's way, not a near-miss std
/// name (`and` → `any`, `list` → `last`), and no repair.
#[test]
fn foreign_keywords_get_alang_hints_and_no_repair() {
    let mut env = env();
    let int = Scheme::mono(Ty::Con("Int".into(), vec![]));
    for n in ["lib.std.list.any", "lib.std.list.last"] {
        env.globals.insert(n.to_string(), int.clone());
    }
    let catch = |n: &str| {
        format!(
            "alang has no `{n}`: (catch-fault (fn () BODY)) gives (Ok v), or (Err (Pair code message)) if BODY faults"
        )
    };
    for (src, hint) in [
        (
            "(and true false)",
            "alang has no `and`: write (if a b false)".to_string(),
        ),
        (
            "(or true false)",
            "alang has no `or`: write (if a true b)".to_string(),
        ),
        (
            "(list 1 2)",
            "alang has no `list`: build a list with Cons … Nil, e.g. (Cons 1 (Cons 2 (Nil)))"
                .to_string(),
        ),
        ("(catch (fn () 1))", catch("catch")),
        ("(try 1)", catch("try")),
    ] {
        let ds = check_expr(&env, &parse_expr(src).unwrap()).expect_err(src);
        assert_eq!(ds[0].code, "resolve.unknown_var", "{src}");
        assert_eq!(ds[0].hint.as_deref(), Some(hint.as_str()), "{src}");
        assert!(ds[0].repair.is_none(), "{src}");
    }
}

/// DX1 §2 (OPEN-7): `(n)` on a value says to drop the parentheses.
#[test]
fn a_value_called_with_no_arguments_says_to_drop_the_parentheses() {
    let ds = check_expr(&env(), &parse_expr("(let ((n 1)) (n))").unwrap()).expect_err("(n)");
    assert_eq!(ds[0].code, "type.not_a_function");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("`n` is a value: write `n`, not `(n)`")
    );
    // With an argument it is a different mistake: no such hint.
    let ds = check_expr(&env(), &parse_expr("(let ((n 1)) (n 2))").unwrap()).expect_err("(n 2)");
    assert_eq!(ds[0].code, "type.not_a_function");
    assert!(ds[0].hint.is_none(), "{:?}", ds[0].hint);
}
