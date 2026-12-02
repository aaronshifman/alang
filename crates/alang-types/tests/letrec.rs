#![allow(clippy::result_large_err)]

use alang_syntax::parse_program;
use alang_types::*;

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

fn run(src: &str) -> Result<Checked, Vec<(String, String)>> {
    check_program(&Env::new(), &parse_program(src).unwrap()).map_err(|ds| {
        let mut v: Vec<(String, String)> = ds
            .into_iter()
            .map(|d| (d.code, d.path.unwrap_or_default()))
            .collect();
        v.sort();
        v
    })
}

fn types(src: &str) -> Vec<(String, String)> {
    run(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn errors(src: &str) -> Vec<(String, String)> {
    run(src)
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn mutual_even_odd_is_typed() {
    // Task 4 adds `div`: `ev`/`od` recurse on `(- n 1)`, which is not structural.
    assert_eq!(
        types(
            "(def ev10 (fn () (letrec ((ev (fn (n) (if (eq n 0) true (od (- n 1))))) \
                                       (od (fn (n) (if (eq n 0) false (ev (- n 1)))))) \
                                (ev 10))))"
        ),
        pairs(&[("ev10", "(-> Unit Bool)")])
    );
}

#[test]
fn a_member_may_capture_an_outer_local() {
    assert_eq!(
        types("(def addk (fn (k xs) (letrec ((go (fn (n) (+ n k)))) (go xs))))"),
        pairs(&[("addk", "(-> Int Int Int)")])
    );
}

#[test]
fn members_are_generalized_for_the_body() {
    let src = format!(
        "{LIST}(def both (fn () (letrec ((len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))) \
                                  (+ (len (Cons 1 (Nil))) (len (Cons true (Nil)))))))"
    );
    assert_eq!(types(&src)[0], ("both".into(), "(-> Unit Int)".into()));
}

#[test]
fn members_are_monomorphic_inside_the_group() {
    let src =
        format!("{LIST}(def bad (fn () (letrec ((f (fn (x) (let ((u (f 1))) (f true))))) (f 1))))");
    assert_eq!(errors(&src)[0].0, "type.mismatch");
}

#[test]
fn mutual_members_are_monomorphic_inside_the_group() {
    let src = "(def bad (fn () (letrec ((f (fn (x) x)) \
                                        (g (fn (y) (let ((u (f 1))) (f true))))) \
                                 (g 1))))";
    assert_eq!(errors(src)[0].0, "type.mismatch");
}

#[test]
fn a_captured_variable_pins_its_type() {
    // `go` mentions `k`'s type, which is not generalizable inside `pin`'s body.
    let src = "(def pin (fn (k) (letrec ((go (fn (x) (let ((u (eq x k))) x)))) (go 1))))";
    assert_eq!(types(src)[0].1, "(-> Int Int)");
    let src = "(def pin2 (fn (k) (letrec ((go (fn (x) (let ((u (eq x k))) x)))) (let ((u (go true))) (go 1)))))";
    assert_eq!(errors(src)[0].0, "type.mismatch");
}

#[test]
fn annotations_are_checked() {
    assert_eq!(
        types("(def a (fn () (letrec ((f : (-> Int Int) (fn (x) (+ x 1)))) (f 1))))")[0].1,
        "(-> Unit Int)"
    );
    assert_eq!(
        errors("(def b (fn () (letrec ((f : (-> Int Bool) (fn (x) (+ x 1)))) (f 1))))")[0].0,
        "type.mismatch"
    );
}

#[test]
fn a_letrec_whose_body_is_a_function_is_a_value() {
    // AM5 (Q3): generalized at top level like any lambda.
    let src = format!(
        "{LIST}(def count (letrec ((go (fn (xs n) (match xs ((Nil) n) ((Cons _ r) (go r (+ n 1))))))) \
                            (fn (xs) (go xs 0))))"
    );
    assert_eq!(
        types(&src)[0],
        ("count".into(), "(forall (a) (-> (List a) Int))".into())
    );
}

#[test]
fn an_annotation_may_use_the_enclosing_definitions_variables_only() {
    // AM4 (Q2): an annotation is converted like `(the T e)`.
    let src = format!(
        "{LIST}(def keep : (forall (a) (-> (List a) (List a))) \
           (fn (xs) (letrec ((go : (-> (List a) (List a)) (fn (ys) ys))) (go xs))))"
    );
    assert!(run(&src).is_ok());
    assert_eq!(
        errors("(def b (fn () (letrec ((f : (-> q q) (fn (x) x))) (f 1))))")[0].0,
        "type.unbound_type_var"
    );
}

#[test]
fn mutual_members_share_their_common_type_parameters() {
    // `f` and `g` are monomorphic in each other's values, so both generalize the same
    // variables: after finalizing they name the same definition-wide parameters, which each
    // member's type uses.
    let src = "(def m (fn () (letrec ((f (fn (x) (g x))) (g (fn (y) (f y)))) \
                             (let ((u (f 1))) (g true)))))";
    let c = run(src).unwrap();
    let d = &c.defs[0];
    let Core::Lam { body, .. } = &d.body else {
        panic!("{:?}", d.body)
    };
    let Core::LetRec { binds, .. } = &**body else {
        panic!("{body:?}")
    };
    assert_eq!(binds[0].tparams, vec![Ty::Gen(1), Ty::Gen(2)]);
    assert_eq!(binds[1].tparams, binds[0].tparams);
    for b in binds {
        let Ty::Fun(p, _, r) = &b.ty else {
            panic!("{:?}", b.ty)
        };
        assert_eq!((&**p, &**r), (&Ty::Gen(1), &Ty::Gen(2)));
    }
    // `m`'s own `a`, then the group's two.
    assert_eq!(d.tyvars.len(), 3);
}

#[test]
fn a_member_is_effect_polymorphic_in_the_body() {
    // `ap`'s row is generalized: the `io` of the unused `g` doesn't reach the pure call.
    assert_eq!(
        types(
            "(def e (fn () (letrec ((ap (fn (f x) (f x)))) \
                             (let ((g (fn () (ap (fn (s) (print s)) \"a\")))) \
                               (ap (fn (n) (+ n 1)) 1)))))"
        )[0]
        .1,
        "(-> Unit Int)"
    );
}

#[test]
fn a_letrec_value_inside_a_let_is_generalized() {
    // AM5 (Q3) for a local `let`.
    assert_eq!(
        types(
            "(def h2 (fn () (let ((h (letrec ((go (fn (x) x))) (fn (y) (go y))))) \
                              (let ((u (h 1))) (h true)))))"
        )[0]
        .1,
        "(-> Unit Bool)"
    );
}

#[test]
fn a_shared_first_order_variable_holds_for_a_body_use() {
    // As golden/scc_first_order.al, locally: `g` compares with `eq`, so the variable it shares
    // with `f` is first-order, and `f` used at a function type is refused.
    assert_eq!(
        errors(
            "(def bad (fn (u) (letrec ((f (fn (x) (g x))) \
                                       (g (fn (y) (if (eq y y) y (f y))))) \
                                (f (fn (z) (+ z 1))))))"
        ),
        pairs(&[("type.not_first_order", "bad/body/fn-body/let-body/arg[0]")])
    );
}
