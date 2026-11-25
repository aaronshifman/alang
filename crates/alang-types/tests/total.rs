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
fn structural_recursion_on_lists_and_trees_is_total() {
    let src = format!(
        "{LIST}(data Tree (Leaf) (Node Tree Int Tree))\n\
         (def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))\n\
         (def sum (fn (t) (match t ((Leaf) 0) ((Node l v r) (+ (sum l) (+ v (sum r)))))))\n\
         (def pairs (fn (xs) (match xs ((Cons x (Cons y r)) (+ 1 (pairs r))) (_ 0))))\n\
         (def nth (fn (n xs) (match xs ((Nil) 0) ((Cons x r) (if (eq n 0) x (nth (- n 1) r))))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("length", "(forall (a) (-> (List a) Int))"),
            ("sum", "(-> Tree Int)"),
            ("pairs", "(forall (a) (-> (List a) Int))"),
            ("nth", "(-> Int (List Int) Int)"),
        ])
    );
}

#[test]
fn other_recursion_may_diverge() {
    let src = format!(
        "{LIST}(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (def swap (fn (xs ys) (match xs ((Nil) 0) ((Cons x r) (swap ys r)))))\n\
         (def apply (fn (f x) (f x)))\n\
         (def go (fn (xs) (match xs ((Nil) 0) ((Cons x r) (apply go r)))))\n\
         (def late (fn (xs) (match xs ((Nil) 0) ((Cons x r) ((fn (u) (late r)) 1)))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("down", "(-> Int (! [div] Int))"),
            ("swap", "(forall (a) (-> (List a) (List a) (! [div] Int)))"),
            ("apply", "(forall (a b e) (-> (-> a (! e b)) a (! e b)))"),
            ("go", "(forall (a) (-> (List a) (! [div] Int)))"),
            ("late", "(forall (a) (-> (List a) (! [div] Int)))"),
        ])
    );
}

#[test]
fn mutual_recursion_is_checked_per_group() {
    let src = "(data Nat (Z) (S Nat))\n\
         (def even (fn (n) (match n ((Z) true) ((S m) (odd m)))))\n\
         (def odd (fn (n) (match n ((Z) false) ((S m) (even m)))))\n\
         (def ieven (fn (n) (if (eq n 0) true (iodd (- n 1)))))\n\
         (def iodd (fn (n) (if (eq n 0) false (ieven (- n 1)))))";
    assert_eq!(
        types(src),
        pairs(&[
            ("even", "(-> Nat Bool)"),
            ("odd", "(-> Nat Bool)"),
            ("ieven", "(-> Int (! [div] Bool))"),
            ("iodd", "(-> Int (! [div] Bool))"),
        ])
    );
}

#[test]
fn calling_a_divergent_function_diverges() {
    assert_eq!(
        types(
            "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(def use (fn (n) (+ 1 (down n))))"
        ),
        pairs(&[
            ("down", "(-> Int (! [div] Int))"),
            ("use", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_pure_annotation_refuses_unproved_recursion() {
    assert_eq!(
        errors("(def down : (-> Int (! [] Int)) (fn (n) (if (<= n 0) 0 (down (- n 1)))))"),
        pairs(&[("type.effect_mismatch", "down/body/fn-body/else/head")])
    );
}

#[test]
fn a_self_referencing_value_diverges_when_evaluated() {
    let checked = run(&format!("{LIST}(def ones (Cons 1 ones))")).unwrap();
    assert!(checked.defs[0].effects.contains(Labels::DIV));
}

#[test]
fn a_let_alias_of_a_strict_subterm_is_structural() {
    let src = format!(
        "{LIST}(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (let ((t r)) (+ 1 (len t)))))))\n\
         (def same (fn (xs) (let ((t xs)) (match xs ((Nil) 0) ((Cons _ r) (same t))))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("len", "(forall (a) (-> (List a) Int))"),
            ("same", "(forall (a) (-> (List a) (! [div] Int)))"),
        ])
    );
}

#[test]
fn the_div_mismatch_explains_itself() {
    let ds = check_program(
        &Env::new(),
        &parse_program("(def down : (-> Int (! [] Int)) (fn (n) (if (<= n 0) 0 (down (- n 1)))))")
            .unwrap(),
    )
    .err()
    .unwrap();
    assert!(
        ds[0]
            .hint
            .as_deref()
            .is_some_and(|h| h.contains("assume-total")),
        "{ds:?}"
    );
}
