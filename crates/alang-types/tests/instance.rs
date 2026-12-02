//! The paused instance (D1.5): a watched thunk's body is checked with the enclosing
//! definition's type variables bound to what the frame's locals hold.
#![allow(clippy::result_large_err)]

use alang_syntax::{AstPath, parse_program};
use alang_types::*;

/// `(def id : (forall (a) (-> a a)) (fn (x) ((fn (d) x) (fn () EXPR))))`, checked watching the
/// thunk, as `debug_probe` does, with `held` as the paused locals.
fn probe(expr: &str, held: &[(String, Shape<String>)]) -> Result<Watched, Vec<String>> {
    let src = format!(
        "(data (Box a) (opaque) (MkBox a))\n\
         (def id : (forall (a) (-> a a)) (fn (x) ((fn (d) x) (fn () {expr}))))"
    );
    let forms = parse_program(&src).unwrap();
    let at = AstPath::root("id").body().fn_body().arg(0);
    check_program_watching(&Env::new(), &forms, &at, held)
        .map(|(_, w)| w.expect("the thunk is watched"))
        .map_err(|ds| ds.into_iter().map(|d| d.code).collect())
}

/// The paused frame holding `x`.
fn held(x: Shape<String>) -> Vec<(String, Shape<String>)> {
    vec![("x".to_string(), x)]
}

/// The type of the watched thunk's body, as the definition's scheme is typed (`Gen(0)` is `a`).
fn ty(w: &Watched) -> Ty {
    // The thunk's type is `(-> Unit T)` with T EXPR's type.
    match &w.ty {
        Ty::Fun(_, _, r) => (**r).clone(),
        t => panic!("not a function: {t:?}"),
    }
}

#[test]
fn a_variable_a_local_shows_is_concrete_in_the_thunk() {
    let w = probe("(+ x 1)", &held(Shape::Scalar("Int"))).unwrap();
    assert_eq!(w.instance, vec![("a".to_string(), "Int".to_string())]);
    assert!(w.clashes.is_empty());
    let w = probe("x", &held(Shape::Scalar("Int"))).unwrap();
    assert_eq!(ty(&w), Ty::int());
}

#[test]
fn without_values_the_variable_stays_rigid() {
    assert_eq!(probe("(+ x 1)", &[]).unwrap_err(), ["type.mismatch"]);
    // A function shows nothing.
    let f = held(Shape::Opaque(Opacity::Function));
    assert_eq!(probe("(+ x 1)", &f).unwrap_err(), ["type.mismatch"]);
    let w = probe("x", &f).unwrap();
    assert!(w.instance.is_empty());
    assert_eq!(ty(&w), Ty::Gen(0));
}

#[test]
fn an_opaque_type_refines_to_itself() {
    let b = Shape::Ctor {
        ty: "Box".into(),
        index: 0,
        fields: vec![Shape::Scalar("Int")],
    };
    let w = probe("x", &held(b)).unwrap();
    assert_eq!(w.instance, vec![("a".to_string(), "(Box Int)".to_string())]);
}

#[test]
fn the_instance_holds_only_inside_the_thunk() {
    // The definition's own body still returns `x : a`: assuming `a = Int` outside the thunk
    // would make no difference here, but a use of `x` at a *different* type in EXPR must fail.
    assert_eq!(
        probe("(string-length x)", &held(Shape::Scalar("Int"))).unwrap_err(),
        ["type.mismatch"]
    );
}

/// `def`, checked watching the lambda at `at` with `held` as the paused locals.
fn probe_def(
    def: &str,
    at: AstPath,
    held: &[(&str, Shape<String>)],
) -> Result<Watched, Vec<String>> {
    let src = format!(
        "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))))\n{def}"
    );
    let forms = parse_program(&src).unwrap();
    let held: Vec<(String, Shape<String>)> = held
        .iter()
        .map(|(n, s)| (n.to_string(), s.clone()))
        .collect();
    check_program_watching(&Env::new(), &forms, &at, &held)
        .map(|(_, w)| w.expect("the thunk is watched"))
        .map_err(|ds| ds.into_iter().map(|d| d.code).collect())
}

#[test]
fn the_instance_is_undone_after_the_thunk() {
    // `u` takes the thunk's type at the instance (N1), but `(+ x 1)` after it is checked at
    // `x : a` again.
    let def = "(def id : (forall (a) (-> a a)) \
               (fn (x) (let ((u ((fn (d) d) (fn () x)))) (+ x 1))))";
    let at = AstPath::root("id").body().fn_body().bind(0).arg(0);
    let x = [("x", Shape::Scalar("Int"))];
    assert_eq!(probe_def(def, at, &x).unwrap_err(), ["type.mismatch"]);
}

#[test]
fn locals_that_disagree_leave_the_variable_rigid() {
    let def = "(def k : (forall (a) (-> a a a)) (fn (x y) ((fn (d) x) (fn () x))))";
    let at = || AstPath::root("k").body().fn_body().arg(0);
    let w = probe_def(
        def,
        at(),
        &[("x", Shape::Scalar("Int")), ("y", Shape::Scalar("String"))],
    )
    .unwrap();
    assert!(w.instance.is_empty());
    assert_eq!(w.clashes, ["a"]);
    // A local that shows nothing agrees with any other.
    let w = probe_def(
        def,
        at(),
        &[
            ("x", Shape::Scalar("Int")),
            ("y", Shape::Opaque(Opacity::Function)),
        ],
    )
    .unwrap();
    assert_eq!(w.instance, vec![("a".to_string(), "Int".to_string())]);
}

#[test]
fn an_arms_equations_hold_on_after_the_thunk() {
    // In the `Lit` arm `t = Int`; the thunk assumes `a = Int` too, and drops only that.
    let def = "(def f : (forall (a t) (-> a (Expr t) t)) \
               (fn (x e) (match e ((Lit n) ((fn (d) n) (fn () (+ x 1)))) ((BoolE b) b))))";
    let at = AstPath::root("f").body().fn_body().arm(0).rhs().arg(0);
    let lit = Shape::Ctor {
        ty: "Expr".into(),
        index: 0,
        fields: vec![Shape::Scalar("Int")],
    };
    let w = probe_def(def, at, &[("x", Shape::Scalar("Int")), ("e", lit)]).unwrap();
    assert_eq!(w.instance, vec![("a".to_string(), "Int".to_string())]);
}
