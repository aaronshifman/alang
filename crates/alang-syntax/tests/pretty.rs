//! PP1: golden layouts of the canonical pretty-printer, one over-long example per form kind.

use alang_syntax::*;

/// Parses one form, checks its flat text is over-long and that the pretty text reads back to
/// the same form, and returns the pretty text.
fn pretty(src: &str) -> String {
    let forms = parse_forms(src).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(forms.len(), 1);
    let form = &forms[0];
    let flat = form.to_sexpr().to_string();
    assert!(
        flat.chars().count() > WIDTH,
        "example is not over-long: {flat}"
    );
    let out = pretty_form(form, WIDTH);
    let back = parse_forms(&out).unwrap_or_else(|e| panic!("{e:?}\n{out}"));
    assert_eq!(&back, &forms, "{out}");
    out
}

#[test]
fn def_with_match_breaks_arms() {
    let src = "(def sum-lengths : (-> (List (List Int)) Int) (fn (xss) (match xss ((Nil) 0) \
               ((Cons xs remaining) (let ((n (length xs)) (m (sum-lengths remaining))) \
               (+ n m))))))";
    assert_eq!(
        pretty(src),
        "\
(def sum-lengths : (-> (List (List Int)) Int)
  (fn (xss)
    (match xss
      ((Nil) 0)
      ((Cons xs remaining)
        (let ((n (length xs)) (m (sum-lengths remaining))) (+ n m))))))"
    );
}

#[test]
fn let_bindings_align_under_the_first() {
    let src = "(def f (let ((alpha (compute-something-long 1 2 3)) \
               (beta (another-function alpha alpha))) (combine alpha beta)))";
    assert_eq!(
        pretty(src),
        "\
(def f
  (let ((alpha (compute-something-long 1 2 3))
        (beta (another-function alpha alpha)))
    (combine alpha beta)))"
    );
}

#[test]
fn letrec_bindings_align_under_the_first() {
    let src = "(def g (letrec ((loop : (-> Int Int) (fn (n) (if (= n 0) 0 (loop (- n 1))))) \
               (other (fn (m) (loop m)))) (other 1000000)))";
    assert_eq!(
        pretty(src),
        "\
(def g
  (letrec ((loop : (-> Int Int) (fn (n) (if (= n 0) 0 (loop (- n 1)))))
           (other (fn (m) (loop m))))
    (other 1000000)))"
    );
}

#[test]
fn a_binding_that_does_not_fit_puts_its_value_below() {
    let src = "(def f (let ((a-long-binding-name (some-function-with-a-long-name argument-one \
               argument-two))) a-long-binding-name))";
    assert_eq!(
        pretty(src),
        "\
(def f
  (let ((a-long-binding-name
          (some-function-with-a-long-name argument-one argument-two)))
    a-long-binding-name))"
    );
}

#[test]
fn do_puts_each_statement_on_its_own_line() {
    let src = "(def h (do (print \"starting the long computation now\") \
               (print \"still computing the thing\") (finish 42)))";
    assert_eq!(
        pretty(src),
        "\
(def h
  (do
    (print \"starting the long computation now\")
    (print \"still computing the thing\")
    (finish 42)))"
    );
}

#[test]
fn if_and_fn_break_after_their_header() {
    let src = "(def k (fn (x) (if (and (> x 100) (< x 2000000)) (report-success \"in range\" x) \
               (report-failure \"out of range\" x))))";
    assert_eq!(
        pretty(src),
        "\
(def k
  (fn (x)
    (if (and (> x 100) (< x 2000000))
      (report-success \"in range\" x)
      (report-failure \"out of range\" x))))"
    );
}

#[test]
fn match_arms_that_fit_stay_flat() {
    let src = "(def m (match (lookup key table) ((Some v) v) ((None) \
               (default-value-for-a-missing-key-in-this-particular-table key))))";
    assert_eq!(
        pretty(src),
        "\
(def m
  (match (lookup key table)
    ((Some v) v)
    ((None) (default-value-for-a-missing-key-in-this-particular-table key))))"
    );
}

#[test]
fn law_breaks_before_its_body() {
    let src = "(law reverse-twice-is-identity (fn (xs ys) (and (== (reverse (reverse xs)) xs) \
               (== (reverse (reverse ys)) ys))))";
    assert_eq!(
        pretty(src),
        "\
(law reverse-twice-is-identity
  (fn (xs ys)
    (and (== (reverse (reverse xs)) xs) (== (reverse (reverse ys)) ys))))"
    );
}

#[test]
fn handle_puts_each_clause_on_its_own_line() {
    let src = "(def run (fn (n) (handle (count-up n) (get (k) (k state-value-here)) \
               (put (s k) (k unit)) (return (x) (Pair x final-state)))))";
    assert_eq!(
        pretty(src),
        "\
(def run
  (fn (n)
    (handle (count-up n)
      (get (k) (k state-value-here))
      (put (s k) (k unit))
      (return (x) (Pair x final-state)))))"
    );
}

#[test]
fn data_keeps_options_on_the_header_line() {
    let src = "(data (Tree a) (opaque) (generate-via gen-tree) (Leaf) (Node (Tree a) a (Tree a)) \
               (Branch : (-> (List (Tree a)) (Tree a))))";
    assert_eq!(
        pretty(src),
        "\
(data (Tree a) (opaque) (generate-via gen-tree)
  (Leaf)
  (Node (Tree a) a (Tree a))
  (Branch : (-> (List (Tree a)) (Tree a))))"
    );
}

#[test]
fn effect_puts_each_op_on_its_own_line() {
    let src = "(effect (State s) (get : (-> s)) (put : (-> s Unit)) \
               (modify : (-> (-> s s) Unit)) (law get-put (fn (x) true)))";
    assert_eq!(
        pretty(src),
        "\
(effect (State s)
  (get : (-> s))
  (put : (-> s Unit))
  (modify : (-> (-> s s) Unit))
  (law get-put (fn (x) true)))"
    );
}

#[test]
fn spec_puts_each_row_on_its_own_line() {
    let src = "(spec sort : (-> (List Int) (List Int)) \
               (requires small (fn (xs) (< (length xs) 1000))) \
               (prop sorted (fn (xs) (sorted? (sort xs)))) \
               (prop permutation (fn (xs) (same-elements? xs (sort xs)))) \
               (prop idempotent-and-stable-under-repeated-application \
               (fn (xs) (== (sort (sort xs)) (sort xs)))))";
    assert_eq!(
        pretty(src),
        "\
(spec sort : (-> (List Int) (List Int))
  (requires small (fn (xs) (< (length xs) 1000)))
  (prop sorted (fn (xs) (sorted? (sort xs))))
  (prop permutation (fn (xs) (same-elements? xs (sort xs))))
  (prop idempotent-and-stable-under-repeated-application
    (fn (xs) (== (sort (sort xs)) (sort xs)))))"
    );
}

#[test]
fn a_long_signature_breaks_by_the_generic_rule() {
    let src = "(def compose-all : (forall (a b c d) (-> (-> c d) (-> b c) (-> a b) \
               (List (-> a a)) (! [IO (State Int) | e] (-> a d)))) (fn (f g h fs) (compose f g h)))";
    assert_eq!(
        pretty(src),
        "\
(def compose-all : (forall (a b c d)
                     (-> (-> c d)
                       (-> b c)
                       (-> a b)
                       (List (-> a a))
                       (! [IO (State Int) | e] (-> a d))))
  (fn (f g h fs) (compose f g h)))"
    );
}

#[test]
fn an_application_keeps_its_first_argument_on_the_head_line() {
    let src = "(def call (some-long-function-name first-argument-value second-argument-value \
               third-argument (nested-call alpha beta gamma delta)))";
    assert_eq!(
        pretty(src),
        "\
(def call
  (some-long-function-name first-argument-value
    second-argument-value
    third-argument
    (nested-call alpha beta gamma delta)))"
    );
}

#[test]
fn an_application_whose_head_and_first_argument_do_not_fit_breaks_both() {
    let src = "(def x (a-really-quite-unreasonably-long-function-name \
               \"with a long string argument that does not fit\" 1 2))";
    assert_eq!(
        pretty(src),
        "\
(def x
  (a-really-quite-unreasonably-long-function-name
    \"with a long string argument that does not fit\"
    1
    2))"
    );
}

#[test]
fn a_form_that_fits_is_its_flat_text() {
    let forms = parse_forms("(def f : (-> Int Int) (fn (x) (+ x 1)))").unwrap();
    assert_eq!(
        pretty_form(&forms[0], WIDTH),
        "(def f : (-> Int Int) (fn (x) (+ x 1)))"
    );
}

#[test]
fn an_atom_wider_than_the_line_overflows_alone() {
    let long = "x".repeat(100);
    let forms = parse_forms(&format!("(def f (g \"{long}\"))")).unwrap();
    assert_eq!(
        pretty_form(&forms[0], WIDTH),
        format!("(def f\n  (g\n    \"{long}\"))")
    );
}

#[test]
fn refines_breaks_by_the_generic_rule() {
    let src = "(refines sort-agrees-with-the-model sort-implementation-fast sort-model-slow \
               via abstraction-fn when invariant)";
    assert_eq!(
        pretty(src),
        "\
(refines sort-agrees-with-the-model
  sort-implementation-fast
  sort-model-slow
  via
  abstraction-fn
  when
  invariant)"
    );
}

#[test]
fn conforms_breaks_by_the_generic_rule() {
    let src = "(conforms state-handler-with-a-long-name State-Effect-With-Long-Name \
               get-then-put-is-identity)";
    assert_eq!(
        pretty(src),
        "\
(conforms state-handler-with-a-long-name
  State-Effect-With-Long-Name
  get-then-put-is-identity)"
    );
}

#[test]
fn effect_law_breaks_by_the_generic_rule() {
    let src = "(effect-law State get-put-round-trip (fn (s) (== (run-state (do (put s) (get)) \
               initial-state) s)))";
    assert_eq!(
        pretty(src),
        "\
(effect-law State
  get-put-round-trip
  (fn (s) (== (run-state (do (put s) (get)) initial-state) s)))"
    );
}

#[test]
fn assume_total_moves_a_long_name_below() {
    let src = "(assume-total \
               a-really-long-definition-name-that-the-checker-cannot-prove-terminates-at-all)";
    assert_eq!(
        pretty(src),
        "\
(assume-total
  a-really-long-definition-name-that-the-checker-cannot-prove-terminates-at-all)"
    );
}

#[test]
fn an_effect_row_keeps_its_tail_with_the_bar() {
    let forms =
        parse_forms("(def f : (! [IO (State Int) (Reader Config) | e] Int) (g 1))").unwrap();
    let out = pretty_form(&forms[0], 30);
    assert_eq!(
        out,
        "\
(def f : (!
           [IO (State Int)
             (Reader Config)
             | e]
           Int)
  (g 1))"
    );
    assert_eq!(parse_forms(&out).unwrap(), forms);
}
