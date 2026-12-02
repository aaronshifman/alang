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
    let pair = "(data (Duo a b) (MkPair a b))\n";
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

#[test]
fn v1_groups_reencode_to_the_same_bytes() {
    let c = rusqlite::Connection::open_in_memory().unwrap();
    c.execute_batch(include_str!("fixtures/legacy-v1.sql"))
        .unwrap();
    let mut s = c.prepare("SELECT kind, bytes FROM groups").unwrap();
    let rows: Vec<(String, Vec<u8>)> = s
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert!(!rows.is_empty());
    let (mut data, mut terms) = (0, 0);
    for (kind, bytes) in rows {
        match kind.as_str() {
            "data" => {
                data += 1;
                assert_eq!(
                    encode_data_group(&decode_data_group(&bytes).unwrap()),
                    bytes
                )
            }
            "term" => {
                terms += 1;
                assert_eq!(
                    encode_term_group(&decode_term_group(&bytes).unwrap()),
                    bytes
                )
            }
            _ => {} // spec/law/assumption groups carry a tag prefix; covered by migrate's test (Task 10)
        }
    }
    assert!(
        data > 0 && terms > 0,
        "{data} data groups, {terms} term groups"
    );
}

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

fn effect(b: &HashedBatch, name: &str) -> Hash {
    b.effect_groups
        .iter()
        .find(|(n, ..)| n == name)
        .map(|(_, h, _)| *h)
        .unwrap()
}

fn member_of<'a>(b: &'a HashedBatch, name: &str) -> &'a HDef {
    let (h, i) = term(b, name);
    let g = b.term_groups.iter().find(|g| g.hash == h).unwrap();
    &g.members[i as usize]
}

#[test]
fn effects_are_hashed_under_their_domain_and_referenced_by_hash() {
    let b = hash(&format!(
        "{ASK}(def f (fn () (handle (+ (ask) 1) (ask (k) (k 41)))))\n(def g (fn () (ask)))"
    ));
    assert_eq!(b.effect_groups.len(), 1);
    let (name, h, bytes) = &b.effect_groups[0];
    assert_eq!(name, "Ask");
    assert_eq!(*h, Hash::of(bytes));
    assert!(bytes.starts_with(b"alang-effect\0"));
    let e = decode_effect(bytes).unwrap();
    assert_eq!(e.params, 0);
    assert_eq!(e.ops.len(), 1);
    assert_eq!(e.ops[0].name, "ask");
    let HCore::Lam { body, .. } = &member_of(&b, "f").body else {
        panic!()
    };
    let HCore::Handle {
        effect: eh,
        clauses,
        ret,
        ..
    } = &**body
    else {
        panic!("{body:?}")
    };
    assert_eq!(eh, h);
    assert_eq!(clauses.len(), 1);
    assert!(ret.is_none());
    // `g`'s type mentions the label by the effect's hash.
    let g = member_of(&b, "g");
    let HTy::Fun(_, row, _) = &g.scheme.ty else {
        panic!()
    };
    let HTy::Row(_, user, _) = &**row else {
        panic!("{row:?}")
    };
    assert_eq!(user.iter().map(|l| l.effect).collect::<Vec<_>>(), vec![*h]);
    // Every group decodes back.
    for g in &b.term_groups {
        assert_eq!(decode_term_group(&g.bytes).unwrap(), g.members);
    }
}

#[test]
fn an_effects_hash_is_its_operations_not_its_name() {
    let a = hash(ASK);
    let b = hash("(effect Tell (ask : (-> Int)))");
    let c = hash("(effect Ask (ask : (-> Bool)))");
    let d = hash("(effect geo.Ask (geo.ask : (-> Int)))");
    assert_eq!(effect(&a, "Ask"), effect(&b, "Tell"));
    assert_ne!(effect(&a, "Ask"), effect(&c, "Ask"));
    assert_eq!(effect(&a, "Ask"), effect(&d, "geo.Ask"));
}

#[test]
fn data_and_effects_are_hashed_in_dependency_order() {
    // D's field mentions Ask, whose operation mentions Foo: the order is Foo, Ask, D,
    // whatever the source order.
    let src = "(data D (D (-> Int (! [Ask] Int))))\n\
               (effect Ask (ask : (-> Foo)))\n\
               (data Foo (Foo Int))\n\
               (def mk (D (fn (x) x)))";
    let b = hash(src);
    let ask = effect(&b, "Ask");
    let (d, _) = data(&b, "D");
    let g = b.data_groups.iter().find(|g| g.hash == d).unwrap();
    let HTy::Fun(_, row, _) = &g.members[0].ctors[0].fields[0] else {
        panic!()
    };
    let HTy::Row(_, user, _) = &**row else {
        panic!()
    };
    assert_eq!(user[0].effect, ask);
    let e = decode_effect(&b.effect_groups[0].2).unwrap();
    let HTy::Con(TyRef::Data { group, .. }, _) = &e.ops[0].result else {
        panic!("{:?}", e.ops[0].result)
    };
    assert_eq!(*group, data(&b, "Foo").0);
    // A user label's arguments are dependencies too.
    let b = hash(
        "(data D (D (-> Int (! [(St Foo)] Int))))\n\
         (effect (St s) (get : (-> s)))\n\
         (data Foo (Foo Int))",
    );
    assert_eq!(b.data_groups.len(), 2);
    let (d, _) = data(&b, "D");
    let g = b.data_groups.iter().find(|g| g.hash == d).unwrap();
    let HTy::Fun(_, row, _) = &g.members[0].ctors[0].fields[0] else {
        panic!()
    };
    let HTy::Row(_, user, _) = &**row else {
        panic!()
    };
    assert_eq!(user[0].effect, effect(&b, "St"));
    let HTy::Con(TyRef::Data { group, .. }, _) = &user[0].args[0] else {
        panic!("{:?}", user[0].args)
    };
    assert_eq!(*group, data(&b, "Foo").0);
}

struct WithEffects(FromBatch, HashMap<String, Hash>);

impl Resolve for WithEffects {
    fn data(&self, name: &str) -> Option<(Hash, u32)> {
        self.0.data(name)
    }

    fn term(&self, name: &str) -> Option<(Hash, u32)> {
        self.0.term(name)
    }

    fn effect(&self, name: &str) -> Option<Hash> {
        self.1.get(name).copied()
    }
}

#[test]
fn effects_outside_the_batch_resolve_through_the_resolver() {
    let user = "(def g (fn () (handle (ask) (ask (k) (k 1)))))";
    let together = hash(&format!("{ASK}{user}"));
    let first_forms = parse_program(ASK).unwrap();
    let first_checked = check_program(&Env::new(), &first_forms).unwrap();
    let first = hash_batch(&first_checked, &first_forms, &NoExternal).unwrap();
    let forms = parse_program(user).unwrap();
    let checked = check_program(&first_checked.env, &forms).unwrap();
    assert_eq!(
        hash_batch(&checked, &forms, &NoExternal).unwrap_err(),
        HashError::Unresolved {
            kind: "effect",
            name: "Ask".into()
        }
    );
    let ext = WithEffects(
        FromBatch(HashMap::new(), HashMap::new()),
        [("Ask".to_string(), effect(&first, "Ask"))].into(),
    );
    let second = hash_batch(&checked, &forms, &ext).unwrap();
    assert!(second.effect_groups.is_empty());
    assert_eq!(term(&second, "g"), term(&together, "g"));
}

#[test]
fn task_rows_and_row_parameters_are_hashed() {
    let b = hash("(def go (fn (s f) (spawn f s)))");
    assert_eq!(member_of(&b, "go").scheme.task_rows.len(), 1);
    let b = hash("(data (Handler e) (H (-> Int (! e Int))))");
    let (h, i) = data(&b, "Handler");
    let g = b.data_groups.iter().find(|g| g.hash == h).unwrap();
    let d = &g.members[i as usize];
    assert_eq!((d.params, d.row_params), (1, 0b1));
    assert_eq!((d.ctors[0].vars, d.ctors[0].row_vars), (0, 1));
    assert_eq!(decode_data_group(&g.bytes).unwrap(), g.members);
}

fn hash_err(src: &str, env: &Env, ext: &dyn Resolve) -> HashError {
    let forms = parse_program(src).unwrap();
    let checked = check_program(env, &forms).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    hash_batch(&checked, &forms, ext).unwrap_err()
}

fn duplicate(a: &str, b: &str) -> HashError {
    HashError::DuplicateEffect {
        names: [a.to_string(), b.to_string()],
    }
}

const TWO_ASKS: &str = "(effect Ask (ask : (-> Int)))\n(effect geo.Ask (geo.ask : (-> Int)))\n";

#[test]
fn two_names_of_one_effect_used_together_are_refused() {
    // H25: the checker sees two effects, but handlers could not tell them apart.
    let src = format!("{TWO_ASKS}(def both (fn () (+ (ask) (geo.ask))))");
    assert_eq!(
        hash_err(&src, &Env::new(), &NoExternal),
        duplicate("Ask", "geo.Ask")
    );
}

#[test]
fn twins_defined_together_without_a_user_of_both_share_one_hash() {
    // Defining both is not a use (H25, as amended): import defines every effect together.
    for src in [
        TWO_ASKS.to_string(),
        format!("{TWO_ASKS}(def one (fn () (ask)))"),
    ] {
        let b = hash(&src);
        assert_eq!(effect(&b, "Ask"), effect(&b, "geo.Ask"), "{src}");
    }
    // Users across the batch count together: one def per twin is refused.
    let src = format!("{TWO_ASKS}(def one (fn () (ask)))\n(def other (fn () (geo.ask)))");
    assert_eq!(
        hash_err(&src, &Env::new(), &NoExternal),
        duplicate("Ask", "geo.Ask")
    );
}

#[test]
fn a_data_field_or_an_operation_that_mentions_both_twins_is_refused() {
    let field = format!("{TWO_ASKS}(data D (D (-> Int (! [Ask geo.Ask] Int))))");
    assert_eq!(
        hash_err(&field, &Env::new(), &NoExternal),
        duplicate("Ask", "geo.Ask")
    );
    let op = format!(
        "{TWO_ASKS}(data (H e) (H (-> Int (! e Int))))\n\
         (effect Both (both : (-> (H [Ask geo.Ask]) Int)))"
    );
    assert_eq!(
        hash_err(&op, &Env::new(), &NoExternal),
        duplicate("Ask", "geo.Ask")
    );
}

#[test]
fn a_twin_defined_beside_one_from_outside_counts_only_when_both_are_used() {
    let first_forms = parse_program(ASK).unwrap();
    let first_checked = check_program(&Env::new(), &first_forms).unwrap();
    let first = hash_batch(&first_checked, &first_forms, &NoExternal).unwrap();
    let ext = WithEffects(
        FromBatch(HashMap::new(), HashMap::new()),
        [("Ask".to_string(), effect(&first, "Ask"))].into(),
    );
    let src = "(effect geo.Ask (geo.ask : (-> Int)))\n(def both (fn () (+ (ask) (geo.ask))))";
    assert_eq!(
        hash_err(src, &first_checked.env, &ext),
        duplicate("Ask", "geo.Ask")
    );
    // The defined twin is not mentioned by any user: accepted.
    let src = "(effect geo.Ask (geo.ask : (-> Int)))\n(def one (fn () (ask)))";
    let b = hash_with(src, &first_checked.env, &ext);
    assert_eq!(effect(&b, "geo.Ask"), effect(&first, "Ask"));
}

#[test]
fn bytes_literals_move_no_existing_hash() {
    // Golden hashes recorded before B1's literal changes: `Lit::Bytes` (hash tag 6) and NaN
    // canonicalisation must not move any of them.
    let golden = [
        (
            "(def x \"a\")",
            "x",
            "68a641456e826bf4fba64bc499201982bed2e55093b207cfe4b6a17b72dea7cc",
        ),
        (
            "(def y (fn (s) (match s (\"a\" 1) (_ 2))))",
            "y",
            "f0d59e54e3c0eabdf4442c93d7c9f21b894aa92ef7a12b9eda0df374be15dc9f",
        ),
        // Floats other than NaN encode by bits as before (recorded at main e7527be).
        (
            "(def x 1.5)",
            "x",
            "2ab726a86ed64ffebac24e7b1b89b81554c9b27a25cc290577d5cc683111d07c",
        ),
        (
            "(def x -0.0)",
            "x",
            "14fcb3095c4ed25b0dbf2d4440ee4e96c7b56c02849493f8d8e28e0e84b87038",
        ),
        (
            "(def x 1.0e-310)",
            "x",
            "475c51466becdd5775a37576b446603d2b7348b9372a71ad189e3c5d0970cf4d",
        ),
    ];
    for (src, name, want) in golden {
        let (h, i) = term(&hash(src), name);
        assert_eq!((h.to_string().as_str(), i), (want, 0), "{src}");
    }
    // A Bytes literal hashes apart from the String with the same bytes.
    assert_ne!(
        term(&hash("(def x #x\"61\")"), "x"),
        term(&hash("(def x \"a\")"), "x")
    );
}

#[test]
fn letrec_moves_no_existing_hash() {
    // Golden hashes recorded at main ca0b54d, before LR1 added `letrec` (hash tag 14): a `let`,
    // a local `fn` that captures, and a top-level recursive group must not move.
    let golden = [
        (
            "(def f (fn (x) (let ((y (+ x 1))) (* y y))))",
            "f",
            "b1dddc12fd3ebb7c7dd390aa55ebbc9e48c9956bdaeb479f7676f9c1c8f88652",
        ),
        (
            "(def g (fn (n) (let ((h (fn (k) (+ k n)))) (h n))))",
            "g",
            "ccae13ddc042577f9d8ab46a40c2ee7addf0d1fcae493e46013a5c1268d4a52b",
        ),
        (
            "(def even? (fn (n) (if (eq n 0) true (odd? (- n 1)))))\n\
             (def odd? (fn (n) (if (eq n 0) false (even? (- n 1)))))",
            "even?",
            "20fc61306bd394f05480ffe64c7624eaf68ac98a3de3d373f406972716de3b3e",
        ),
    ];
    for (src, name, want) in golden {
        let (h, i) = term(&hash(src), name);
        assert_eq!((h.to_string().as_str(), i), (want, 0), "{src}");
    }
}
