#![allow(clippy::result_large_err)]

use std::collections::HashMap;

use alang_store::*;
use alang_syntax::parse_program;
use alang_types::{Env, check_program};

fn hash(src: &str) -> HashedBatch {
    hash_with(src, &Env::new(), &NoExternal)
}

fn hash_with(src: &str, env: &Env, ext: &dyn Resolve) -> HashedBatch {
    let forms = parse_program(src).unwrap();
    let checked = check_program(env, &forms).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    hash_batch(&checked, &forms, ext).unwrap()
}

/// The (group, index) of a definition or data type by name.
fn term(b: &HashedBatch, name: &str) -> (Hash, u32) {
    b.term_names
        .iter()
        .find(|(n, ..)| n == name)
        .map(|(_, h, i)| (*h, *i))
        .unwrap()
}

fn data(b: &HashedBatch, name: &str) -> (Hash, u32) {
    b.data_names
        .iter()
        .find(|(n, ..)| n == name)
        .map(|(_, h, i)| (*h, *i))
        .unwrap()
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

#[test]
fn renaming_locals_keeps_hashes() {
    assert_eq!(
        term(&hash("(def f (fn (x) (let ((y x)) y)))"), "f"),
        term(&hash("(def f (fn (a) (let ((b a)) b)))"), "f")
    );
    assert_eq!(
        term(
            &hash(&format!(
                "{LIST}(def g (fn (xs) (match xs ((Nil) 0) ((Cons h _) h))))"
            )),
            "g"
        ),
        term(
            &hash(&format!(
                "{LIST}(def g (fn (ys) (match ys ((Nil) 0) ((Cons z _) z))))"
            )),
            "g"
        )
    );
}

#[test]
fn renaming_definitions_and_types_keeps_hashes() {
    assert_eq!(
        term(&hash("(def f (fn (x) x))"), "f"),
        term(&hash("(def g (fn (x) x))"), "g")
    );
    assert_eq!(
        data(&hash("(data (List a) (Nil) (Cons a (List a)))"), "List"),
        data(&hash("(data (Lst b) (Nil) (Cons b (Lst b)))"), "Lst")
    );
}

#[test]
fn meaningful_changes_change_hashes() {
    assert_ne!(term(&hash("(def f 1)"), "f"), term(&hash("(def f 2)"), "f"));
    assert_ne!(
        term(&hash("(def f (fn (x y) x))"), "f"),
        term(&hash("(def f (fn (x y) y))"), "f")
    );
    assert_ne!(
        term(&hash("(def f (fn (x) x))"), "f"),
        term(&hash("(def f : (-> Int Int) (fn (x) x))"), "f")
    );
    assert_ne!(
        term(&hash("(def f 0.0)"), "f"),
        term(&hash("(def f -0.0)"), "f")
    );
    // Constructor names are part of a data type (show prints them).
    assert_ne!(
        data(&hash("(data (List a) (Nil) (Cons a (List a)))"), "List"),
        data(&hash("(data (List a) (Empty) (Cons a (List a)))"), "List")
    );
}

#[test]
fn mutual_recursion_is_independent_of_definition_order() {
    let even = "(def even? (fn (n) (if (eq n 0) true (odd? (- n 1)))))\n";
    let odd = "(def odd? (fn (n) (if (eq n 0) false (even? (- n 1)))))\n";
    let a = hash(&format!("{even}{odd}"));
    let b = hash(&format!("{odd}{even}"));
    assert_eq!(term(&a, "even?"), term(&b, "even?"));
    assert_eq!(term(&a, "odd?"), term(&b, "odd?"));
    assert_eq!(term(&a, "even?").0, term(&a, "odd?").0, "one group");
    assert_ne!(term(&a, "even?").1, term(&a, "odd?").1);
    assert_eq!(a.term_groups.len(), 1);
}

#[test]
fn references_go_through_hashes() {
    let a = hash("(def one 1)\n(def two (+ one 1))");
    let b = hash("(def one 2)\n(def two (+ one 1))");
    assert_ne!(term(&a, "two"), term(&b, "two"));
    assert_eq!(a.term_groups.len(), 2);
}

struct FromBatch(HashMap<String, (Hash, u32)>, HashMap<String, (Hash, u32)>);

impl Resolve for FromBatch {
    fn data(&self, name: &str) -> Option<(Hash, u32)> {
        self.0.get(name).copied()
    }

    fn term(&self, name: &str) -> Option<(Hash, u32)> {
        self.1.get(name).copied()
    }
}

#[test]
fn hashes_do_not_depend_on_how_definitions_are_batched() {
    let together = hash(&format!(
        "{LIST}(def one (Cons 1 (Nil)))\n(def two (Cons 2 one))"
    ));
    let first_src = format!("{LIST}(def one (Cons 1 (Nil)))");
    let first_forms = parse_program(&first_src).unwrap();
    let first_checked = check_program(&Env::new(), &first_forms).unwrap();
    let first = hash_batch(&first_checked, &first_forms, &NoExternal).unwrap();
    let ext = FromBatch(
        first
            .data_names
            .iter()
            .map(|(n, h, i)| (n.clone(), (*h, *i)))
            .collect(),
        first
            .term_names
            .iter()
            .map(|(n, h, i)| (n.clone(), (*h, *i)))
            .collect(),
    );
    let second = hash_with("(def two (Cons 2 one))", &first_checked.env, &ext);
    assert_eq!(term(&second, "two"), term(&together, "two"));
    assert_eq!(term(&first, "one"), term(&together, "one"));
}

#[test]
fn unresolved_names_are_errors() {
    let first_src = "(def one 1)";
    let first_forms = parse_program(first_src).unwrap();
    let first_checked = check_program(&Env::new(), &first_forms).unwrap();
    let forms = parse_program("(def two (+ one 1))").unwrap();
    let checked = check_program(&first_checked.env, &forms).unwrap();
    assert_eq!(
        hash_batch(&checked, &forms, &NoExternal).unwrap_err(),
        HashError::Unresolved {
            kind: "definition",
            name: "one".into()
        }
    );
}

#[test]
fn hashed_groups_decode_back() {
    let b = hash(&format!(
        "{LIST}(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))\n(def q (quote (len (Nil))))"
    ));
    for g in &b.term_groups {
        assert_eq!(decode_term_group(&g.bytes).unwrap(), g.members);
        assert_eq!(g.hash, Hash::of(&g.bytes));
    }
    for g in &b.data_groups {
        assert_eq!(decode_data_group(&g.bytes).unwrap(), g.members);
    }
}

#[test]
fn mutually_recursive_data_types_form_one_group() {
    let b = hash("(data Tree (Node Int Forest))\n(data Forest (FNil) (FCons Tree Forest))");
    assert_eq!(b.data_groups.len(), 1);
    assert_eq!(data(&b, "Tree").0, data(&b, "Forest").0);
    let c = hash("(data Forest (FNil) (FCons Tree Forest))\n(data Tree (Node Int Forest))");
    assert_eq!(data(&b, "Tree"), data(&c, "Tree"));
}

#[test]
fn constructor_less_data_types_are_distinguished_by_name() {
    assert_ne!(
        data(&hash("(data Meters)"), "Meters"),
        data(&hash("(data Feet)"), "Feet")
    );
    assert_ne!(
        data(&hash("(data (P a))"), "P"),
        data(&hash("(data (Q a))"), "Q")
    );
    // Types with constructors still ignore their name.
    assert_eq!(
        data(&hash("(data (A a) (MkA a))"), "A"),
        data(&hash("(data (B a) (MkA a))"), "B")
    );
}

#[test]
fn quantifier_order_does_not_affect_hashes() {
    assert_eq!(
        term(
            &hash("(def k : (forall (a b) (-> a b a)) (fn (x y) x))"),
            "k"
        ),
        term(
            &hash("(def k : (forall (b a) (-> a b a)) (fn (x y) x))"),
            "k"
        )
    );
}

#[test]
fn inconsistent_forms_and_checked_are_errors() {
    let forms = parse_program("(data Foo (MkFoo))").unwrap();
    let other = parse_program("(def x 1)").unwrap();
    let checked = check_program(&Env::new(), &other).unwrap();
    assert_eq!(
        hash_batch(&checked, &forms, &NoExternal).unwrap_err(),
        HashError::Inconsistent("Foo".into())
    );
}

#[test]
fn equal_shape_groups_hash_deterministically() {
    // Every member has the same shape (`(fn (x) (CALLEE x))`), so the canonical order falls back
    // to input position. Hashing the same source twice therefore gives the same result.
    //
    // Documented limitation: renaming the members of such a group (or reordering them in the
    // source) *may* change the group hash, because members whose shapes tie are ordered by name.
    let src = "(def f (fn (x) (g x)))\n(def g (fn (x) (h x)))\n(def h (fn (x) (f x)))";
    let a = hash(src);
    let b = hash(src);
    assert_eq!(a.term_groups.len(), 1);
    assert_eq!(a.term_groups[0].members.len(), 3);
    assert_eq!(a.term_groups[0].hash, b.term_groups[0].hash);
    for n in ["f", "g", "h"] {
        assert_eq!(term(&a, n), term(&b, n));
    }
}

#[test]
fn de_bruijn_indices_distinguish_nested_pattern_variables() {
    let pair = "(data (Pair a b) (MkPair a b))\n";
    let with = |body: &str| {
        hash(&format!(
            "{pair}(def f (fn (p) (match p ((MkPair x (MkPair y z)) {body}))))"
        ))
    };
    let (x, y, z) = (with("x"), with("y"), with("z"));
    assert_ne!(term(&x, "f"), term(&z, "f"));
    assert_ne!(term(&x, "f"), term(&y, "f"));
    assert_ne!(term(&y, "f"), term(&z, "f"));
}

#[test]
fn de_bruijn_indices_distinguish_shadowed_lets() {
    // Inner body is the shadowing `x` (index 0) versus the outer binding (index 1, renamed).
    let shadowed = hash("(def f (let ((x 1)) (let ((x (+ x 1))) x)))");
    let outer = hash("(def f (let ((x 1)) (let ((y (+ x 1))) x)))");
    assert_ne!(term(&shadowed, "f"), term(&outer, "f"));
}
