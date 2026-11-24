use alang_syntax::{RefinesDecl, parse_program, read_all, refines_from};
use alang_types::{Env, Position, check_program, elaborate_refines, type_text};

const PROGRAM: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fsort (fn (xs) (isort xs)))
(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))
(def two (fn (x y) x))
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def bag-ok? (fn (b) true))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag (isort xs))))))
(def sort-bag (fn (xs) (Bag (isort xs))))
(data Fn (Fn (-> Int Int)))
(def mk (fn (x) (Fn (fn (y) x))))
(def mk2 (fn (x) (Fn (fn (y) y))))
(def x1 (fn (xs) (isort xs)))
(def list-ok? (fn (xs) (eq (len xs) 0)))
(def bag-merge (fn (a b) (match a ((Bag xs) (match b ((Bag ys) (Bag xs)))))))
(def lmerge (fn (xs ys) (ins (len xs) (isort ys))))
(def answer 42)
(def model-answer 42)";

fn env() -> Env {
    check_program(&Env::new(), &parse_program(PROGRAM).unwrap())
        .unwrap()
        .env
}

fn decl(src: &str) -> RefinesDecl {
    refines_from(&read_all(src).unwrap()[0], 0).unwrap()
}

fn shown(src: &str) -> (String, Vec<Position>) {
    let r = elaborate_refines(&env(), &decl(src)).unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
    (type_text(&r.checked.scheme.to_surface()), r.mapped)
}

fn code(src: &str) -> (String, Option<String>, String) {
    let ds = elaborate_refines(&env(), &decl(src)).unwrap_err();
    (
        ds[0].code.clone(),
        ds[0].path.clone(),
        ds[0].message.clone(),
    )
}

#[test]
fn without_via_the_property_is_at_fs_argument_types() {
    assert_eq!(
        shown("(refines agree fsort isort)"),
        ("(-> (List Int) Bool)".to_string(), vec![])
    );
}

#[test]
fn via_maps_the_positions_that_differ() {
    assert_eq!(
        shown("(refines bagged bag-sort isort via unbag)"),
        (
            "(-> Bag Bool)".to_string(),
            vec![Position::Arg(0), Position::Result]
        )
    );
    // Only the result differs: the argument unifies directly, which is tried first.
    assert_eq!(
        shown("(refines res sort-bag isort via unbag)").1,
        vec![Position::Result]
    );
    assert_eq!(Position::Arg(0).to_string(), "argument 1");
    assert_eq!(Position::Result.to_string(), "result");
}

#[test]
fn when_wraps_the_mapped_arguments() {
    let (ty, mapped) = shown("(refines w bag-sort isort via unbag when bag-ok?)");
    assert_eq!(ty, "(-> Bag Bool)");
    assert_eq!(mapped, vec![Position::Arg(0), Position::Result]);
}

#[test]
fn when_with_no_mapped_argument_is_refused() {
    let (c, p, _) = code("(refines w sort-bag isort via unbag when bag-ok?)");
    assert_eq!(
        (c.as_str(), p.as_deref()),
        ("refines.when_without_via", Some("w"))
    );
}

#[test]
fn arity_must_agree() {
    let (c, p, m) = code("(refines a two isort)");
    assert_eq!((c.as_str(), p.as_deref()), ("refines.arity", Some("a")));
    assert!(
        m.contains("`two` takes 2") && m.contains("`isort` takes 1"),
        "{m}"
    );
}

#[test]
fn a_position_that_fits_neither_way_names_itself() {
    let (c, p, m) = code("(refines m len isort)");
    assert_eq!((c.as_str(), p.as_deref()), ("type.mismatch", Some("m")));
    assert!(m.starts_with("result:"), "{m}");
    let (c, _, m) = code("(refines m bag-sort len via unbag)");
    assert_eq!(c, "type.mismatch");
    assert!(m.starts_with("result:") && m.contains("unbag"), "{m}");
}

#[test]
fn via_and_when_must_have_the_right_shapes() {
    let (c, _, m) = code("(refines m bag-sort isort via answer)");
    assert_eq!(c, "type.mismatch");
    assert!(m.contains("`via`"), "{m}");
    let (c, _, m) = code("(refines m bag-sort isort via unbag when len)");
    assert_eq!(c, "type.mismatch");
    assert!(m.contains("`when`"), "{m}");
}

#[test]
fn unknown_names_are_the_checkers_errors() {
    assert_eq!(code("(refines u nope isort)").0, "resolve.unknown_var");
    assert_eq!(
        code("(refines u fsort isort via nope)").0,
        "resolve.unknown_var"
    );
}

#[test]
fn the_comparison_must_be_first_order() {
    let (c, p, _) = code("(refines nf mk mk2)");
    assert_eq!(
        (c.as_str(), p.as_deref()),
        ("type.not_first_order", Some("nf"))
    );
}

#[test]
fn parameters_never_capture_the_compared_names() {
    assert_eq!(shown("(refines c x1 isort)").0, "(-> (List Int) Bool)");
}

#[test]
fn arity_zero_is_an_example() {
    // (fn () …) takes unit.
    assert_eq!(shown("(refines z answer model-answer)").0, "(-> Unit Bool)");
}

#[test]
fn a_when_that_fits_the_wrong_type_names_the_position() {
    let (c, p, m) = code("(refines w bag-sort isort via unbag when list-ok?)");
    assert_eq!((c.as_str(), p.as_deref()), ("type.mismatch", Some("w")));
    assert!(m.starts_with("argument 1:"), "{m}");
}

#[test]
fn the_precondition_is_one_nested_conjunction() {
    use alang_types::Core;
    let r = elaborate_refines(
        &env(),
        &decl("(refines mm bag-merge lmerge via unbag when bag-ok?)"),
    )
    .unwrap();
    let mut body = &r.checked.body;
    while let Core::Lam { body: b, .. } = body {
        body = b;
    }
    let is_bool = |c: &Core, v: bool| matches!(c, Core::Lit(alang_syntax::Lit::Bool(b)) if *b == v);
    let Core::If(pre, _, tail) = body else {
        panic!("not an if: {body:#?}")
    };
    assert!(is_bool(tail, true), "{body:#?}");
    let Core::If(_, _, f) = &**pre else {
        panic!("precondition is not a conjunction: {pre:#?}")
    };
    assert!(is_bool(f, false), "{pre:#?}");
}

#[test]
fn a_via_that_maps_nothing_is_refused() {
    let (c, p, m) = code("(refines a fsort isort via unbag)");
    assert_eq!(
        (c.as_str(), p.as_deref()),
        ("refines.via_unused", Some("a"))
    );
    assert!(m.contains("`via unbag` maps nothing"), "{m}");
}
