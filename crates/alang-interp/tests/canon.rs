//! Canonical-via in the interpreter (L1 A6, A7): `eq`, `compare`, `hash` and `show` see a
//! canonical type's values through its canonical function. Every run checks leaks.
#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

const SRC: &str = "(data L (N) (C Int L))
(data M (MapLeaf) (MapNode Int Int M M))
(def go (fn (acc m) (match m ((MapLeaf) acc) ((MapNode k _ l r) (go (C k (go acc r)) l)))))
(def to-list (fn (m) (go (N) m)))
(data D (canonical-via self-eq) (D Int))
(def self-eq (fn (d) (if (eq d (D 1)) 0 1)))
(data Mp (canonical-via mp-list) (Mp M))
(def mp-list (fn (p) (match p ((Mp m) (to-list m)))))
(def tail (C 7 (N)))
(data G (canonical-via g-view) (G Int))
(def g-view (fn (g) (match g ((G n) (C n tail)))))
(def spine (fn (n m) (if (<= n 0) m (spine (- n 1) (MapNode n 0 (MapLeaf) m)))))
(data Ms (MsNil) (MsCons Mp Ms))
(def mps (fn (n m acc) (if (<= n 0) acc (mps (- n 1) m (MsCons (Mp m) acc)))))
(def cb-of (fn (n) (Cb n (fn (x) (+ x n)))))
(def cb-id (fn (c) (match c ((Cb n _) n))))
(data Cb (generate-via cb-of) (canonical-via cb-id) (Cb Int (-> Int Int)))
(def w-cb (fn (w) (match w ((W c _) c))))
(data W (canonical-via w-cb) (W Cb (-> Int Int)))";

fn ev_with(e: &str, max_steps: u64) -> Result<String, Diagnostic> {
    ev_config(
        e,
        Config {
            max_steps,
            ..Config::default()
        },
    )
}

fn ev_config(e: &str, cfg: Config) -> Result<String, Diagnostic> {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SRC).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let cfg = Config {
        check_leaks: true,
        no_reuse: true,
        ..cfg
    };
    match eval(&c, e, &cfg) {
        Ok(Evaluated {
            outcome: EvalOutcome::Value(v),
            ..
        }) => Ok(v),
        Ok(o) => panic!("{e}: {o:?}"),
        Err(ds) => Err(ds.into_iter().next().unwrap()),
    }
}

fn ev(e: &str) -> Result<String, Diagnostic> {
    ev_with(e, 1_000_000)
}

#[test]
fn shapes_with_the_same_view_are_equal() {
    assert_eq!(
        ev("(let ((a (Mp (MapNode 2 0 (MapNode 1 0 (MapLeaf) (MapLeaf)) (MapLeaf)))) (b (Mp (MapNode 1 0 (MapLeaf) (MapNode 2 0 (MapLeaf) (MapLeaf)))))) (Pair (eq a b) (Pair (compare a b) (eq (hash a) (hash b)))))").unwrap(),
        "(Pair true (Pair 0 true))"
    );
    // Without the canonical function the shapes differ.
    assert_eq!(
        ev("(eq (MapNode 2 0 (MapNode 1 0 (MapLeaf) (MapLeaf)) (MapLeaf)) (MapNode 1 0 (MapLeaf) (MapNode 2 0 (MapLeaf) (MapLeaf))))").unwrap(),
        "false"
    );
}

// check_leaks is on: an unwound canonical call leaves nothing allocated.
#[test]
fn canonical_functions_nest_at_most_64_deep_and_the_fault_is_located_there() {
    for e in [
        "(eq (Pair 1 (D 2)) (Pair 1 (D 3)))",
        "(show (D 2))",
        "(hash (D 2))",
        "(compare (D 2) (D 3))",
        // eval's value, shown in the machine.
        "(D 2)",
    ] {
        let d = ev(e).unwrap_err();
        assert_eq!(d.code, "eval.stack_overflow", "{e}: {d:?}");
        assert!(
            d.message
                .contains("canonical functions run more than 64 deep, one inside another")
                && d.message.contains("in `self-eq`"),
            "{e}: {}",
            d.message
        );
    }
}

/// A10: `eq` of one word skips the canonical call, which could only agree.
#[test]
fn pointer_equal_arguments_skip_the_canonical_call() {
    assert_eq!(
        ev("(let ((a (D 2))) (Pair (eq a a) (compare a a)))").unwrap(),
        "(Pair true 0)"
    );
}

#[test]
fn eval_shows_values_through_the_canonical_function() {
    assert_eq!(
        ev("(Mp (MapNode 1 0 (MapLeaf) (MapLeaf)))").unwrap(),
        "(C 1 (N))"
    );
    // The canonical function reads a global: the value is shown before globals are released.
    assert_eq!(ev("(G 1)").unwrap(), "(C 1 (C 7 (N)))");
    assert_eq!(
        ev("(Pair (G 1) tail)").unwrap(),
        "(Pair (C 1 (C 7 (N))) (C 7 (N)))"
    );
}

#[test]
fn canonical_calls_charge_the_budget() {
    // Measured: the raw run takes about 5600 steps, the canonical one about 11300.
    const STEPS: u64 = 8000;
    let raw = "(let ((a (spine 200 (MapLeaf))) (b (spine 200 (MapLeaf)))) (eq a b))";
    let canonical =
        "(let ((a (Mp (spine 200 (MapLeaf)))) (b (Mp (spine 200 (MapLeaf))))) (eq a b))";
    // Building the values and comparing them structurally fits the budget.
    assert_eq!(ev_with(raw, STEPS).unwrap(), "true");
    // The canonical calls' steps count too.
    assert_eq!(ev(canonical).unwrap(), "true");
    let d = ev_with(canonical, STEPS).unwrap_err();
    assert_eq!(d.code, "eval.budget_exceeded", "{d:?}");
}

/// Each pair of canonical values is released once its comparison is done, not when the walk
/// ends: `eq` over 200 maps of 50 holds the canonical lists of one pair at a time.
#[test]
fn canonical_values_are_released_per_subtree() {
    // Measured: building the values needs about 2250 words, the comparison about 300 more.
    // Holding every pair's canonical lists to the end would need 400 lists of 50.
    let e =
        "(let ((m (spine 50 (MapLeaf))) (a (mps 200 m (MsNil))) (b (mps 200 m (MsNil)))) (eq a b))";
    let cfg = Config {
        max_steps: 100_000_000,
        max_heap_words: 4000,
        ..Config::default()
    };
    assert_eq!(ev_config(e, cfg).unwrap(), "true");
}

/// A type that holds a function is compared, hashed and shown through its canonical view
/// (Task 12b): two callbacks with one id are one value, and it shows as `(f c)`.
#[test]
fn a_type_holding_a_function_is_seen_through_its_canonical_view() {
    assert_eq!(
        ev("(let ((a (Cb 1 (fn (x) x))) (b (cb-of 1))) (Pair (eq a b) (Pair (compare a (cb-of 2)) (eq (hash a) (hash b)))))").unwrap(),
        "(Pair true (Pair -1 true))"
    );
    assert_eq!(ev("(eq (cb-of 1) (cb-of 2))").unwrap(), "false");
    assert_eq!(ev("(show (Cb 3 (fn (x) x)))").unwrap(), "\"(cb-of 3)\"");
    assert_eq!(ev("(Pair (cb-of 3) 1)").unwrap(), "(Pair (cb-of 3) 1)");
}

/// A view that holds another canonical type that holds a function: W is compared through its
/// Cb, which is compared through its id.
#[test]
fn a_view_may_hold_another_canonical_type_that_holds_a_function() {
    assert_eq!(
        ev("(let ((a (W (Cb 1 (fn (x) x)) (fn (x) x))) (b (W (cb-of 1) (fn (x) (* x 2))))) (Pair (eq a b) (Pair (compare a (W (cb-of 2) (fn (x) x))) (eq (hash a) (hash b)))))").unwrap(),
        "(Pair true (Pair -1 true))"
    );
    assert_eq!(
        ev("(eq (W (cb-of 1) (fn (x) x)) (W (cb-of 2) (fn (x) x)))").unwrap(),
        "false"
    );
    assert_eq!(
        ev("(show (W (cb-of 3) (fn (x) x)))").unwrap(),
        "\"(cb-of 3)\""
    );
}

/// Code in todo that still holds an old version of a canonical type keeps that version's
/// canonical function: `h` is stale after `T` loses `B`, and the current `t-id` takes the new
/// `T`, whose constructors are numbered differently.
#[test]
fn an_old_version_of_a_type_keeps_its_own_canonical_function() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def t-id (fn (t) (match t ((A n) n) (_ 0))))
(data T (canonical-via t-id) (A Int) (B))
(def h (fn (x) (Pair (show (A x)) (eq (B) (A x)))))",
    )
    .unwrap();
    let cfg = Config {
        check_leaks: true,
        ..Config::default()
    };
    let run = |c: &Codebase, e: &str| match eval(c, e, &cfg) {
        Ok(Evaluated {
            outcome: EvalOutcome::Value(v),
            ..
        }) => v,
        other => panic!("{e}: {other:?}"),
    };
    assert_eq!(run(&c, "(h 5)"), "(Pair \"5\" false)");
    let u = c
        .update("T", "(data T (canonical-via t-id) (E) (A Int))")
        .unwrap();
    assert!(u.todo.iter().any(|t| t.name == "h"), "{u:?}");
    assert_eq!(run(&c, "(h 5)"), "(Pair \"5\" false)");
    // Current code sees the new type through the current t-id.
    c.define("(def h2 (fn (x) (Pair (show (A x)) (eq (E) (A x)))))")
        .unwrap();
    assert_eq!(run(&c, "(h2 0)"), "(Pair \"0\" true)");
    assert_eq!(run(&c, "(h2 5)"), "(Pair \"5\" false)");
}

/// An update that would close a canonical cycle sends T's view to todo (its type did not
/// move): T keeps its old view, which returns the old U, so comparing either type ends.
#[test]
fn a_view_left_in_todo_by_a_would_be_cycle_still_ends() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def t-u (fn (t) (match t ((T n) (U n)))))
(data T (canonical-via t-u) (T Int))
(data U (U Int))
(def u-t (fn (u) (match u ((U n) (T n)))))",
    )
    .unwrap();
    let u = c
        .update("U", "(data U (canonical-via u-t) (U Int))")
        .unwrap();
    assert!(u.todo.iter().any(|t| t.name == "t-u"), "{u:?}");
    let cfg = Config {
        check_leaks: true,
        max_steps: 100_000,
        ..Config::default()
    };
    for (e, want) in [
        (
            "(Pair (eq (U 1) (U 1)) (eq (U 1) (U 2)))",
            "(Pair true false)",
        ),
        (
            "(Pair (eq (T 1) (T 1)) (compare (T 1) (T 2)))",
            "(Pair true -1)",
        ),
        ("(show (Pair (U 1) (T 2)))", "\"(Pair (U 1) (U 2))\""),
    ] {
        match eval(&c, e, &cfg) {
            Ok(Evaluated {
                outcome: EvalOutcome::Value(v),
                ..
            }) => assert_eq!(v, want, "{e}"),
            other => panic!("{e}: {other:?}"),
        }
    }
}
