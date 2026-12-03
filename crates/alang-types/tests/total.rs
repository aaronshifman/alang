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

fn type_of(src: &str, name: &str) -> String {
    types(src)
        .into_iter()
        .find(|(n, _)| n == name)
        .unwrap_or_else(|| panic!("{src}: no {name}"))
        .1
}

// Gap 1: recursion through the heap (Landin's knot). A read of a function from a Ref may call
// back into the reader.
#[test]
fn landins_knot_diverges() {
    let f = "(def f (fn (xs) (match xs ((Nil) ((ref-get cell) xs)) ((Cons _ r) (f r)))))\n";
    let knot = "(def knot (fn () (let ((u (ref-set! (fn (x) (f x)) cell))) (f (Nil)))))";
    let cell = "(def cell : (Ref (-> (List Int) (! [st] Int))) (ref (fn (x) 0)))\n";
    assert_eq!(
        type_of(&format!("{LIST}{cell}{f}"), "f"),
        "(-> (List Int) (! [st div] Int))"
    );
    // `f` diverges, so it no longer fits the cell's [st] row: the knot cannot be tied.
    assert_eq!(
        errors(&format!("{LIST}{cell}{f}{knot}")),
        pairs(&[("type.effect_mismatch", "knot/body/fn-body/bind[0]/arg[1]")])
    );
    // The cell keeps its row exactly, and the hint says so (not that [st] allows too little).
    let ds = check_program(
        &Env::new(),
        &parse_program(&format!("{LIST}{cell}{f}{knot}")).unwrap(),
    )
    .err()
    .unwrap();
    assert_eq!(ds[0].message, "expected effects [st div], found [st]");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "a row inside a type constructor's argument (Ref, Array, Chan, a data type…; a \
             function type's row there included) is kept exactly, so these rows must be equal; a function read out \
             of a Ref or a data value is widened to fit only once bound to a name"
        )
    );
    // A cell whose row allows div takes `f`, and tying the knot diverges.
    let open = "(def cell : (Ref (-> (List Int) (! [st div] Int))) (ref (fn (x) 0)))\n";
    let src = format!("{LIST}{open}{f}{knot}");
    assert_eq!(type_of(&src, "f"), "(-> (List Int) (! [st div] Int))");
    assert_eq!(type_of(&src, "knot"), "(-> Unit (! [st div] Int))");
}

#[test]
fn reading_first_order_values_from_the_heap_is_total() {
    let src = format!(
        "{LIST}(def get (fn (r) (+ 1 (ref-get r))))\n\
         (def at (fn (a) (match (array-get 0 a) ((Nil) 0) ((Cons x _) (+ x 1)))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("get", "(-> (Ref Int) (! [st] Int))"),
            ("at", "(-> (Array (List Int)) (! [st exn] Int))"),
        ])
    );
}

#[test]
fn reading_functions_or_unknown_values_from_the_heap_diverges() {
    let src = "(def call (fn (a) ((array-get 0 a) 1)))\n\
         (def get (fn (r) (ref-get r)))\n\
         (def take (fn (c) (recv c)))\n\
         (def apply (fn (g x) (g x)))\n\
         (def passed (fn (r) (apply ref-get r)))\n\
         (def pure (fn (r) (+ 1 ((ref-get r) 2))))";
    for (name, ty) in types(src).into_iter().filter(|(n, _)| n != "apply") {
        assert!(ty.contains("div"), "{name} : {ty}");
    }
    // A cell of plain data passed to `ref-get` as a value stays total.
    assert_eq!(
        type_of(
            "(def apply (fn (g x) (g x)))\n(def ints (fn (r) (+ 1 (apply ref-get r))))",
            "ints"
        ),
        "(-> (Ref Int) (! [st] Int))"
    );
}

#[test]
fn a_closed_row_refuses_a_heap_read_of_a_function() {
    let ds = check_program(
        &Env::new(),
        &parse_program(
            "(def call : (-> (Ref (-> Int (! [st] Int))) (! [st] Int)) (fn (r) ((ref-get r) 1)))",
        )
        .unwrap(),
    )
    .expect_err("a closed [st] row lacks div");
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("call/body/fn-body/head/head"));
    assert!(
        ds[0]
            .hint
            .as_deref()
            .is_some_and(|h| h.contains("Ref") && h.contains("assume-total")),
        "{ds:?}"
    );
}

// Gap 2: negative data types. Matching one may unpack a function that takes the type itself.
#[test]
fn a_negative_data_type_diverges_when_matched() {
    let rec = "(data Rec (R (-> Rec (! [] Int))))\n";
    assert_eq!(
        types(&format!("{rec}(def w (fn (r) (match r ((R g) (g r)))))")),
        pairs(&[("w", "(-> Rec (! [div] Int))")])
    );
    // `w` diverges, so it no longer fits the pure field: omega cannot be built.
    assert_eq!(
        errors(&format!(
            "{rec}(def w (fn (r) (match r ((R g) (g r)))))\n(def omega (fn () (w (R w))))"
        )),
        pairs(&[("type.effect_mismatch", "omega/body/fn-body/arg[0]/arg[0]")])
    );
    // With a field that allows every effect (A5), omega checks and diverges.
    assert_eq!(
        types(
            "(data Rec (R (-> Rec Int)))\n(def w (fn (r) (match r ((R g) (g r)))))\n\
             (def omega (fn () (w (R w))))"
        )[1],
        (
            "omega".to_string(),
            "(-> Unit (! [io st exn div async] Int))".to_string()
        )
    );
}

#[test]
fn negativity_through_a_type_parameter() {
    let src = "(data (Neg a) (N (-> a (! [] Int))))\n\
         (data Rec2 (R2 (Neg Rec2)))\n\
         (def w2 (fn (r) (match r ((R2 (N g)) (g r)))))\n\
         (def neg (fn (n) (match n ((N g) (g 1)))))";
    assert_eq!(
        types(src),
        pairs(&[
            ("w2", "(-> Rec2 (! [div] Int))"),
            ("neg", "(-> (Neg Int) Int)"),
        ])
    );
}

#[test]
fn negativity_in_gadts_and_mutual_groups() {
    let src = "(data G (MkG : (-> (-> G (! [] Int)) G)))\n\
         (data A (MkA B))\n\
         (data B (MkB (-> A (! [] Int))))\n\
         (def g (fn (x) (match x ((MkG h) (h x)))))\n\
         (def b (fn (x) (match x ((MkB h) 0))))";
    assert_eq!(
        types(src),
        pairs(&[("g", "(-> G (! [div] Int))"), ("b", "(-> B (! [div] Int))"),])
    );
}

#[test]
fn a_positive_recursive_type_is_not_negative() {
    let src = "(data Stream (S Int (-> Unit (! [] Stream))))\n\
         (def head (fn (s) (match s ((S x _) x))))";
    assert_eq!(type_of(src, "head"), "(-> Stream Int)");
}

// For negativity only, a mutable cell's parameter counts as covariant: a knot through the heap
// needs a stored function, and reading one from the heap already has div.
#[test]
fn a_self_reference_inside_a_ref_is_not_negative() {
    // `Option` is the built-in `(data (Option a) (None) (Some a))`.
    let src = "(data Node (Node Int (Ref (Option Node))))\n\
         (def val (fn (n) (match n ((Node v _) v))))";
    assert_eq!(type_of(src, "val"), "(-> Node Int)");
    for cell in ["Array", "Chan", "Mutex"] {
        let src = format!(
            "(data Node (Node Int ({cell} Node)))\n(def val (fn (n) (match n ((Node v _) v))))"
        );
        assert_eq!(type_of(&src, "val"), "(-> Node Int)", "{cell}");
    }
}

#[test]
fn a_self_reference_under_an_arrow_inside_a_ref_is_negative() {
    let src = "(data N (N (Ref (-> N Int))))\n(def k (fn (n) (match n ((N _) 0))))";
    assert_eq!(type_of(src, "k"), "(-> N (! [div] Int))");
}

#[test]
fn the_negative_match_mismatch_explains_itself() {
    let ds = check_program(
        &Env::new(),
        &parse_program(
            "(data Rec (R (-> Rec (! [] Int))))\n\
             (def b : (-> Rec (! [] Int)) (fn (r) (match r ((R _) 0))))",
        )
        .unwrap(),
    )
    .expect_err("a closed [] row lacks div");
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
    assert!(
        ds[0].hint.as_deref().is_some_and(
            |h| h.contains("`Rec` is a negative data type") && h.contains("assume-total")
        ),
        "{ds:?}"
    );
}

#[test]
fn reading_functions_through_with_mutex_or_await_diverges() {
    let src = "(def lock (fn (m) (with-mutex (fn (g) (Pair g (g 1))) m)))\n\
         (def wait (fn (t) ((await t) 1)))";
    for (name, ty) in types(src) {
        assert!(ty.contains("div"), "{name} : {ty}");
    }
    let src = "(def lock (fn (m) (with-mutex (fn (n) (Pair n (+ n 1))) m)))\n\
         (def wait (fn (t) (+ 1 (await t))))";
    for (name, ty) in types(src) {
        assert!(!ty.contains("div"), "{name} : {ty}");
    }
}

// Totality checker corner cases.
#[test]
fn partial_application_of_a_member_diverges() {
    let src = format!("{LIST}(def f (fn (xs y) (match xs ((Nil) y) ((Cons _ r) ((f r) y)))))");
    assert!(type_of(&src, "f").contains("div"), "{}", type_of(&src, "f"));
}

#[test]
fn a_member_under_quote_or_splice_diverges() {
    let src = format!(
        "{LIST}(def f (fn (xs) (match xs ((Nil) (quote 0)) ((Cons _ r) (quote (splice (f r)))))))"
    );
    assert!(type_of(&src, "f").contains("div"), "{}", type_of(&src, "f"));
}

#[test]
fn shadowing_a_parameter_forgets_it() {
    let src = format!(
        "{LIST}(def h (fn (xs) (let ((xs (Cons 0 (Cons 0 xs)))) (match xs ((Nil) 0) ((Cons _ r) (h r))))))\n\
         (def k (fn (xs) (match (Cons 0 (Cons 0 xs)) ((Nil) 0) ((Cons _ xs) (match xs ((Nil) 0) ((Cons _ r) (k r)))))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("h", "(-> (List Int) (! [div] Int))"),
            ("k", "(-> (List Int) (! [div] Int))"),
        ])
    );
}

#[test]
fn the_decreasing_position_may_differ_between_members() {
    let src = format!(
        "{LIST}(def a (fn (xs n) (match xs ((Nil) 0) ((Cons _ r) (b n r)))))\n\
         (def b (fn (n ys) (match ys ((Nil) 0) ((Cons _ r) (a r n)))))"
    );
    for (name, ty) in types(&src) {
        assert!(!ty.contains("div"), "{name} : {ty}");
    }
}

/// `Cb` holds a function but is compared through its Int id (canonical-via, Task 12b): eq is
/// legal at it, yet a read of one from the heap may call its function, so it has `div`.
const CB: &str = "(def cb-id (fn (c) (match c ((Cb n _) n))))
(data Cb (canonical-via cb-id) (Cb Int (-> Int Int)))\n";

#[test]
fn reading_a_canonical_type_that_holds_a_function_from_the_heap_diverges() {
    let src = format!("{CB}(def get (fn (r) (match (ref-get r) ((Cb n _) n))))");
    assert_eq!(type_of(&src, "get"), "(-> (Ref Cb) (! [st div] Int))");
    // A Ref of plain data stays total.
    let src = format!("{CB}(def get (fn (r) (cb-id (Cb (ref-get r) (fn (n) n)))))");
    assert_eq!(type_of(&src, "get"), "(-> (Ref Int) (! [st] Int))");
    let src = format!("{CB}(def get (fn (r) (eq (ref-get r) (Cb 1 (fn (n) n)))))");
    assert_eq!(type_of(&src, "get"), "(-> (Ref Cb) (! [st div] Bool))");
}

/// A polymorphic eq-constrained heap read has `div`: its type variable may become `Cb`, a
/// first-order (eq-able) type that holds a function, so the knot can be tied through it.
#[test]
fn a_polymorphic_eq_constrained_heap_read_diverges() {
    let get = "(def get (fn (r x) (let ((v (ref-get r))) (if (eq v x) v x))))\n";
    let src = format!("{CB}{get}");
    assert_eq!(
        type_of(&src, "get"),
        "(forall (a) (-> (Ref a) a (! [st div] a)))"
    );
    // At Cb: the read function is called; the call keeps `div`.
    let knot = "(def cell : (Ref Cb) (ref (Cb 0 (fn (n) n))))\n\
                (def f (fn (n) (match (get cell (Cb 0 (fn (m) m))) ((Cb _ g) (g n)))))";
    let src = format!("{CB}{get}{knot}");
    assert!(type_of(&src, "f").contains("div"), "{}", type_of(&src, "f"));
}

/// A type holding a canonical type that holds a function holds one too: a read has `div`.
#[test]
fn reading_a_type_that_holds_a_canonical_function_holder_diverges() {
    let src =
        format!("{CB}(data U (U Cb Int))\n(def get (fn (r) (match (ref-get r) ((U _ n) n))))");
    assert_eq!(type_of(&src, "get"), "(-> (Ref U) (! [st div] Int))");
}

/// An annotation's type variable is a skolem; eq on it does not make a heap read of it total,
/// so a closed row without `div` is refused.
#[test]
fn an_annotated_eq_constrained_heap_read_without_div_is_refused() {
    let ds = check_program(
        &Env::new(),
        &parse_program(
            "(def get : (forall (a) (-> (Ref a) a (! [st] a)))
  (fn (r x) (let ((v (ref-get r))) (if (eq v x) v x))))",
        )
        .unwrap(),
    )
    .expect_err("a closed [st] row lacks div");
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
    assert!(
        ds[0].hint.as_deref().is_some_and(|h| h.contains("ref-get")),
        "{ds:?}"
    );
}
