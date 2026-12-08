//! `(assume-total h)` vouches for `h`'s own recursion only: a `div` that comes in through
//! `h`'s function arguments still reaches the caller.

use alang_syntax::parse_program;
use alang_types::*;

/// `h` calls its argument, whose row may have `div`.
const H: &str = "(def h : (forall (e) (-> (-> Int (! [div | e] Int)) Int (! [div | e] Int))) \
                 (fn (f k) (f k)))";

/// A function that loops, and one that does not.
const D: &str = "(def d (fn (x) (d x)))\n(def inc (fn (x) (+ x 1)))";

/// The types of `src`'s definitions, checked after `pre` with `assumed` assumed total.
fn after(pre: &str, assumed: &[&str], src: &str) -> Vec<(String, String)> {
    let mut env = Env::new();
    for n in assumed {
        env.assumed.insert(n.to_string());
    }
    let env = check_program(&env, &parse_program(pre).unwrap())
        .unwrap_or_else(|e| panic!("{pre}: {e:?}"))
        .env;
    check_program(&env, &parse_program(src).unwrap())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn a_diverging_argument_to_an_assumed_total_callee_reaches_the_caller() {
    let pre = format!("{H}\n{D}");
    assert_eq!(
        after(
            &pre,
            &["h"],
            "(def top (fn (k) (h d k)))\n\
             (def lam (fn (k) (h (fn (y) (d y)) k)))"
        ),
        pairs(&[
            ("top", "(-> Int (! [div] Int))"),
            ("lam", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_total_argument_to_an_assumed_total_callee_stays_total() {
    let pre = format!("{H}\n{D}");
    assert_eq!(
        after(
            &pre,
            &["h"],
            "(def top (fn (k) (h inc k)))\n\
             (def lam (fn (k) (h (fn (y) (+ y 1)) k)))"
        ),
        pairs(&[("top", "(-> Int Int)"), ("lam", "(-> Int Int)")])
    );
}

#[test]
fn a_refused_div_from_an_argument_says_the_claim_does_not_cover_it() {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(&format!("{H}\n{D}")).unwrap())
        .unwrap()
        .env;
    let src = "(def bad : (-> Int (! [] Int)) (fn (k) (h d k)))";
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(ds[0].code, "type.effect_mismatch");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "`h` is assumed total, which covers its own recursion but not the functions passed \
             to it: an argument here may diverge, so the call has `div`; add div to the \
             enclosing annotation's row, or pass a total function"
        )
    );
}

#[test]
fn an_assumed_total_callee_shows_its_arguments_div_through_its_row_variable() {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(H).unwrap()).unwrap().env;
    assert_eq!(
        type_text(&env.globals["h"].to_surface()),
        "(forall (e) (-> (-> Int (! e Int)) Int (! e Int)))"
    );
}

#[test]
fn the_claim_still_covers_the_callees_own_recursion() {
    let hr = "(def hr : (forall (e) (-> (-> Int (! [div | e] Int)) Int (! [div | e] Int))) \
              (fn (f k) (if (<= k 0) (f k) (hr f (- k 1)))))";
    let pre = format!("{hr}\n{D}");
    assert_eq!(
        after(
            &pre,
            &["hr"],
            "(def ok (fn (k) (hr inc k)))\n(def bad (fn (k) (hr d k)))"
        ),
        pairs(&[("ok", "(-> Int Int)"), ("bad", "(-> Int (! [div] Int))")])
    );
}

#[test]
fn a_claim_in_the_same_batch_lets_an_arguments_div_through() {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let src = format!(
        "{H}\n{D}\n(def top (fn (k) (h d k)))\n(def lam (fn (k) (h (fn (y) (d y)) k)))\n\
         (def ok (fn (k) (h inc k)))"
    );
    let types: Vec<(String, String)> = check_program(&env, &parse_program(&src).unwrap())
        .unwrap()
        .defs
        .iter()
        .filter(|d| ["top", "lam", "ok"].contains(&d.name.as_str()))
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect();
    assert_eq!(
        types,
        pairs(&[
            ("top", "(-> Int (! [div] Int))"),
            ("lam", "(-> Int (! [div] Int))"),
            ("ok", "(-> Int Int)"),
        ])
    );
}

#[test]
fn a_callback_of_a_callback_lets_div_through() {
    let pre = format!(
        "{D}\n\
         (def hh : (forall (e) (-> (-> (-> Int (! [div | e] Int)) (! [div | e] Int)) (! [div | e] Int))) \
            (fn (g) (g (fn (x) x))))"
    );
    assert_eq!(
        after(
            &pre,
            &["hh"],
            "(def bad (fn (k) (hh (fn (f) (d k)))))\n\
             (def ok (fn (k) (hh (fn (f) k))))\n\
             (def calls (fn (k) (hh (fn (f) (f k)))))"
        ),
        pairs(&[
            ("bad", "(forall (a) (-> a (! [div] Int)))"),
            ("ok", "(-> Int Int)"),
            // `hh` says the function it passes may diverge, so calling it may.
            ("calls", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_div_the_claim_cannot_route_through_a_tail_keeps_the_claims_div() {
    // `h3`'s argument row names no variable to carry its `div` to the caller: the claim cannot
    // tell the argument's divergence from the callee's own, so `div` stays. `hl`'s is under a
    // covariant type constructor, so it goes through the tail like a direct argument's.
    let pre = format!(
        "(data (List a) (Nil) (Cons a (List a)))\n{D}\n\
         (def h3 : (-> (-> Int (! [div] Int)) Int (! [div] Int)) (fn (f k) (f k)))\n\
         (def hl : (forall (e) (-> (List (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (fs k) (match fs ((Nil) k) ((Cons f _) (f k)))))"
    );
    assert_eq!(
        after(
            &pre,
            &["h3", "hl"],
            "(def bad (fn (k) (h3 d k)))\n(def lam (fn (k) (h3 (fn (y) (+ y 1)) k)))\n\
             (def bad1 (fn (k) (hl (Cons d (Nil)) k)))\n\
             (def ok1 (fn (k) (hl (Cons inc (Nil)) k)))"
        ),
        pairs(&[
            ("bad", "(-> Int (! [div] Int))"),
            ("lam", "(-> Int (! [div] Int))"),
            ("bad1", "(-> Int (! [div] Int))"),
            ("ok1", "(-> Int Int)"),
        ])
    );
}

/// A covariant type constructor's argument is an input like a direct parameter: its rows lose
/// `div`, and a diverging function the caller puts in it brings `div` through the tail.
#[test]
fn a_covariant_type_argument_lets_div_through() {
    let pre = format!(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (data (Two a) (Two a (-> Int (! [] a))))\n{D}\n\
         (def hl : (forall (e) (-> (List (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (fs k) (match fs ((Nil) k) ((Cons f _) (f k)))))\n\
         (def ho : (forall (e) (-> (Option (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (o k) (match o ((None) k) ((Some f) (f k)))))\n\
         (def ht : (forall (e) (-> (Two (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (t k) (match t ((Two f g) ((g k) (f k))))))\n\
         (def hn : (forall (e) (-> (List (Option (-> Int (! [div | e] Int)))) Int (! [div | e] Int))) \
            (fn (fs k) (match fs ((Cons (Some f) _) (f k)) (_ k))))"
    );
    let all = ["hl", "ho", "ht", "hn"];
    assert_eq!(
        seen(&pre, &all, "hn"),
        "(forall (e) (-> (List (Option (-> Int (! e Int)))) Int (! e Int)))"
    );
    assert_eq!(
        after(
            &pre,
            &all,
            "(def l1 (fn (k) (hl (Cons d (Nil)) k)))\n\
             (def l2 (fn (k) (hl (Cons inc (Nil)) k)))\n\
             (def o1 (fn (k) (ho (Some d) k)))\n\
             (def o2 (fn (k) (ho (Some inc) k)))\n\
             (def t1 (fn (k) (ht (Two inc (fn (x) d)) k)))\n\
             (def t2 (fn (k) (ht (Two inc (fn (x) inc)) k)))\n\
             (def n1 (fn (k) (hn (Cons (Some d) (Nil)) k)))\n\
             (def n2 (fn (k) (hn (Cons (Some inc) (Nil)) k)))"
        ),
        pairs(&[
            ("l1", "(-> Int (! [div] Int))"),
            ("l2", "(-> Int Int)"),
            ("o1", "(-> Int (! [div] Int))"),
            ("o2", "(-> Int Int)"),
            ("t1", "(-> Int (! [div] Int))"),
            ("t2", "(-> Int Int)"),
            ("n1", "(-> Int (! [div] Int))"),
            ("n2", "(-> Int Int)"),
        ])
    );
}

/// A contravariant argument is an output of the callee (it hands the sink a function), like a
/// callback's parameter: its rows keep `div`, and only the result spine loses it.
#[test]
fn a_contravariant_type_argument_keeps_its_rows() {
    let pre = format!(
        "(data (Sink a) (Sink (-> a (! [] Int))))\n{D}\n\
         (def hs : (forall (e) (-> (Sink (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (s k) (match s ((Sink f) (f (fn (x) (d x)))))))\n\
         (def hc : (forall (e) (-> (-> (Sink (-> Int (! [div | e] Int))) (! [div | e] Int)) \
                                   (! [div | e] Int))) \
            (fn (g) (g (Sink (fn (f) 0)))))"
    );
    let all = ["hs", "hc"];
    assert_eq!(
        seen(&pre, &all, "hs"),
        "(forall (e) (-> (Sink (-> Int (! [div | e] Int))) Int (! e Int)))"
    );
    // Twice contravariant: the function `hc` gives the sink comes from `hc`'s caller.
    assert_eq!(
        seen(&pre, &all, "hc"),
        "(forall (e) (-> (-> (Sink (-> Int (! e Int))) (! e Int)) (! e Int)))"
    );
    assert_eq!(
        after(
            &pre,
            &all,
            "(def ok (fn (k) (hs (Sink (fn (g) 0)) k)))\n\
             (def c1 (fn (k) (hc (fn (s) (match s ((Sink f) (f d)))))))\n\
             (def c2 (fn (k) (hc (fn (s) (match s ((Sink f) (f inc)))))))"
        ),
        pairs(&[
            ("ok", "(-> Int Int)"),
            ("c1", "(forall (a) (-> a (! [div] Int)))"),
            ("c2", "(forall (a) (-> a Int))"),
        ])
    );
}

/// An invariant argument (a function both taken and given, a cell, a GADT's or a row
/// parameter) can carry `div` either way: the claim removes nothing.
#[test]
fn an_invariant_type_argument_keeps_the_claims_div() {
    let pre = format!(
        "(data (Inv a) (Inv (-> a (! [] a))))\n\
         (data (Box a) (Box (Ref a)))\n\
         (data (G a) (GI : (-> Int (G Int))) (GF : (forall (a) (-> a (G a)))))\n{D}\n\
         (def hi : (forall (e) (-> (Inv (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (v k) (match v ((Inv f) ((f (fn (x) x)) k)))))\n\
         (def hb : (forall (e) (-> (Box (-> Int (! [st div | e] Int))) Int (! [st div | e] Int))) \
            (fn (b k) (match b ((Box r) ((ref-get r) k)))))\n\
         (def hr : (forall (e) (-> (Option (Ref (-> Int (! [st div | e] Int)))) Int (! [st div | e] Int))) \
            (fn (o k) (match o ((Some r) ((ref-get r) k)) ((None) k))))\n\
         (def hg : (forall (e) (-> (G (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (g k) (match g ((GF f) (f k)))))"
    );
    let all = ["hi", "hb", "hr", "hg"];
    assert_eq!(
        seen(&pre, &all, "hi"),
        "(forall (e) (-> (Inv (-> Int (! [div | e] Int))) Int (! [div | e] Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "hb"),
        "(forall (e) (-> (Box (-> Int (! [st div | e] Int))) Int (! [st div | e] Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "hr"),
        "(forall (e) (-> (Option (Ref (-> Int (! [st div | e] Int)))) Int (! [st div | e] Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "hg"),
        "(forall (e) (-> (G (-> Int (! [div | e] Int))) Int (! [div | e] Int)))"
    );
}

/// A type constructor may hold its parameter contravariantly: `hs` hands the sink a function
/// that loops, so taking `div` off that row would let a sink that calls it look total.
#[test]
fn a_contravariant_type_parameter_keeps_its_div() {
    let pre = format!(
        "(data (Sink a) (Sink (-> a (! [] Int))))\n{D}\n\
         (def hs : (forall (e) (-> (Sink (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (s k) (match s ((Sink f) (f (fn (x) (d x)))))))"
    );
    let mut env = Env::new();
    env.assumed.insert("hs".into());
    let env = check_program(&env, &parse_program(&pre).unwrap())
        .unwrap()
        .env;
    let src = "(def bad (fn (k) (hs (Sink (fn (g) (g 1))) k)))";
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:#?}");
}

/// A closed `[div]` row written in a data type's constructor field never shows in the
/// callee's scheme, so no row variable carries a function's `div` from it to the caller: the
/// claim removes nothing. Before, `h` lost its `div` and `top` typed total, though it loops.
/// The field's `div` need not involve the type's arguments (`E`), may sit in a data type a
/// field names (`Deep`), or in a label's argument or an operation's signature.
#[test]
fn a_div_in_a_data_types_field_keeps_the_claims_div() {
    let pre = format!(
        "(data (D a) (D (-> a (! [div] Int))))\n\
         (data (E a) (E a (-> Int (! [div] Int))))\n\
         (data (Deep a) (Deep (Option (D a))))\n\
         (data (Rec a) (Leaf) (Node (Rec a) (-> Int (! [div] Int))))\n\
         (effect Ask (ask : (-> (D Int))))\n{D}\n\
         (def h : (-> (D Int) Int (! [div] Int)) (fn (b k) (match b ((D f) (f k)))))\n\
         (def h2 : (forall (a) (-> (E a) Int (! [div] Int))) (fn (b k) (match b ((E _ f) (f k)))))\n\
         (def h3 : (-> (Deep Int) Int (! [div] Int)) \
            (fn (b k) (match b ((Deep (Some (D f))) (f k)) ((Deep (None)) k))))\n\
         (def h4 : (-> (Rec Int) Int (! [div] Int)) \
            (fn (b k) (match b ((Leaf) k) ((Node _ f) (f k)))))\n\
         (def h5 : (-> Int (! [div Ask] Int)) (fn (k) (match (ask) ((D f) (f k)))))"
    );
    let all = ["h", "h2", "h3", "h4", "h5"];
    assert_eq!(seen(&pre, &all, "h"), "(-> (D Int) Int (! [div] Int))");
    assert_eq!(
        seen(&pre, &all, "h2"),
        "(forall (a) (-> (E a) Int (! [div] Int)))"
    );
    assert_eq!(seen(&pre, &all, "h3"), "(-> (Deep Int) Int (! [div] Int))");
    assert_eq!(seen(&pre, &all, "h4"), "(-> (Rec Int) Int (! [div] Int))");
    assert_eq!(seen(&pre, &all, "h5"), "(-> Int (! [div Ask] Int))");
    let mut env = Env::new();
    for n in all {
        env.assumed.insert(n.into());
    }
    let env = check_program(&env, &parse_program(&pre).unwrap())
        .unwrap()
        .env;
    for src in [
        "(def top : (-> Int (! [] Int)) (fn (k) (h (D d) k)))",
        "(def top : (-> Int (! [] Int)) (fn (k) (h2 (E 0 d) k)))",
    ] {
        let ds = check_program(&env, &parse_program(src).unwrap())
            .err()
            .unwrap_or_else(|| panic!("{src}: accepted"));
        assert_eq!(ds[0].code, "type.effect_mismatch", "{src}: {ds:#?}");
    }
}

/// A refining constructor's result arguments are written in the data type too: matching `TF`
/// tells `h` its argument `x` is a function with a closed `[div]` row, which it may call.
#[test]
fn a_div_in_a_refining_constructors_result_keeps_the_claims_div() {
    let pre = format!(
        "(data (D a) (D (-> a (! [div] Int))))\n\
         (data (T a) (TF : (T (-> Int (! [div] Int)))) (TD : (T (D Int))))\n{D}\n\
         (def h : (forall (a) (-> (T a) a Int (! [div] Int))) \
            (fn (t x k) (match t ((TF) (x k)) ((TD) (match x ((D f) (f k)))))))"
    );
    assert_eq!(
        seen(&pre, &["h"], "h"),
        "(forall (a) (-> (T a) a Int (! [div] Int)))"
    );
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(&pre).unwrap())
        .unwrap()
        .env;
    for src in [
        "(def top : (-> Int (! [] Int)) (fn (k) (h (TF) d k)))",
        "(def top : (-> Int (! [] Int)) (fn (k) (h (TD) (D d) k)))",
    ] {
        let ds = check_program(&env, &parse_program(src).unwrap())
            .err()
            .unwrap_or_else(|| panic!("{src}: accepted"));
        assert_eq!(ds[0].code, "type.effect_mismatch", "{src}: {ds:#?}");
    }
}

/// More variance shapes: a phantom parameter holds nothing, so its rows are left alone and the
/// claim stands; mutually recursive data types are followed to their fixpoint; a type
/// parameter next to a row parameter is followed while the row argument is left as written;
/// `Task` and `Code` count as invariant; a data type with a `div` field named by a label on the
/// result spine keeps the claim's `div`.
#[test]
fn variance_through_phantom_mutual_and_mixed_parameters() {
    let pre = format!(
        "(data (P a) (P Int))\n\
         (data (A a) (AN) (A (B a)))\n(data (B a) (BN) (B a (A a)))\n\
         (data (M a e) (M (-> Unit (! e a))))\n\
         (data (Tk a) (Tk (Task a)))\n\
         (data (D a) (D (-> a (! [div] Int))))\n\
         (effect (St s) (peek : (-> s)))\n{D}\n\
         (def hp : (forall (e) (-> (P (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (p k) k))\n\
         (def ha : (forall (e) (-> (A (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (x k) (match x ((A (B f _)) (f k)) (_ k))))\n\
         (def hm : (forall (e r) (-> (M (-> Int (! [div | e] Int)) r) Int (! [div | e] Int))) \
            (fn (m k) k))\n\
         (def ht : (forall (e) (-> (Tk (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (t k) k))\n\
         (def hs : (-> Int (! [div (St (D Int))] Int)) (fn (k) k))"
    );
    let all = ["hp", "ha", "hm", "ht", "hs"];
    assert_eq!(
        seen(&pre, &all, "hp"),
        "(forall (e) (-> (P (-> Int (! [div | e] Int))) Int (! e Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "ha"),
        "(forall (e) (-> (A (-> Int (! e Int))) Int (! e Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "hm"),
        "(forall (e e1) (-> (M (-> Int (! e Int)) e1) Int (! e Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "ht"),
        "(forall (e) (-> (Tk (-> Int (! [div | e] Int))) Int (! [div | e] Int)))"
    );
    assert_eq!(
        seen(&pre, &all, "hs"),
        "(-> Int (! [div (St (D Int))] Int))"
    );
    assert_eq!(
        after(
            &pre,
            &all,
            "(def a1 (fn (k) (ha (A (B d (AN))) k)))\n\
             (def a2 (fn (k) (ha (A (B inc (AN))) k)))"
        ),
        pairs(&[("a1", "(-> Int (! [div] Int))"), ("a2", "(-> Int Int)"),])
    );
}

/// A data type's row parameter carries an input row too, and an effect's label arguments flow
/// both ways: the claim cannot route their `div`, so it removes nothing.
#[test]
fn a_div_in_a_row_argument_or_a_label_argument_keeps_the_claims_div() {
    let pre = format!(
        "(data (Handler e) (H (-> Int (! e Int))))\n\
         (effect (State s) (get : (-> s)) (put : (-> s Unit)))\n{D}\n\
         (def hh : (forall (e) (-> (Handler [div | e]) Int (! [div | e] Int))) \
            (fn (h k) (match h ((H f) (f k)))))\n\
         (def hg : (forall (e) (-> Unit (! [div (State (-> Int (! [div | e] Int))) | e] Int))) \
            (fn (u) ((get) 0)))"
    );
    let mut env = Env::new();
    env.assumed.insert("hh".into());
    env.assumed.insert("hg".into());
    let env = check_program(&env, &parse_program(&pre).unwrap())
        .unwrap_or_else(|e| panic!("{e:?}"))
        .env;
    for src in [
        "(def bad : (-> Int (! [] Int)) (fn (k) (hh (H d) k)))",
        "(def bad : (-> Unit (! [] Int)) \
         (fn (u) (handle (hg u) (get (k) (k d)) (put (x k) (k unit)))))",
    ] {
        let ds = check_program(&env, &parse_program(src).unwrap())
            .err()
            .unwrap_or_else(|| panic!("{src}: accepted"));
        assert_eq!(ds[0].code, "type.effect_mismatch", "{src}: {ds:#?}");
    }
}

#[test]
fn a_claim_that_removes_nothing_says_so_when_refused() {
    let h3 = "(def h3 : (-> (-> Int (! [div] Int)) Int (! [div] Int)) (fn (f k) (f k)))";
    let mut env = Env::new();
    env.assumed.insert("h3".into());
    let env = check_program(&env, &parse_program(&format!("{h3}\n{D}")).unwrap())
        .unwrap()
        .env;
    let src = "(def bad : (-> Int (! [] Int)) (fn (k) (h3 inc k)))";
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "`h3` is assumed total, but the claim removes nothing: a parameter's row has `div` \
             (a closed row, or one inside a type or effect argument or an operation's signature); \
             write that row without div, as a row variable e that is also on the result's row"
        )
    );
}

/// `pre`'s definition `name`'s type, as users see it with `assumed` assumed total.
fn seen(pre: &str, assumed: &[&str], name: &str) -> String {
    let mut env = Env::new();
    for n in assumed {
        env.assumed.insert(n.to_string());
    }
    let env = check_program(&env, &parse_program(pre).unwrap())
        .unwrap_or_else(|e| panic!("{pre}: {e:?}"))
        .env;
    type_text(&env.globals[name].to_surface())
}

/// Asserts that, with `h` from `pre` assumed total, a closure that calls `h` does not fit the
/// cell `h` reads it from: the cell's row has no `div`, and the call keeps it. Without the
/// check `kn` typed as `[st]` and looped (`h` reads the closure, which calls `h` again with the
/// same cell). `wrap` builds `h`'s argument from the cell `r`.
fn knot_refused(pre: &str, wrap: &str) {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(pre).unwrap())
        .unwrap_or_else(|e| panic!("{pre}: {e:?}"))
        .env;
    let src = format!(
        "(def kn (fn (k) (let ((r (ref (fn (x) (+ x 1)))) \
                               (u (ref-set! (fn (x) (h {wrap} x)) r))) \
                           (h {wrap} k))))"
    );
    let ds = check_program(&env, &parse_program(&src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:#?}");
    assert_eq!(
        ds[0].expected.as_deref(),
        Some("(Ref (-> Int (! [st div] Int)))"),
        "{ds:#?}"
    );
}

/// `h`'s own read of a function from a cell the caller passes in has `div`: the caller may
/// have stored a closure that calls `h` (Landin's knot). The claim cannot tell that read's
/// `div` from `h`'s own recursion, so it removes nothing, and the knot does not type.
#[test]
fn a_function_read_from_a_ref_argument_keeps_the_claims_div() {
    let pre = "(def h : (-> (Ref (-> Int (! [st] Int))) Int (! [st div] Int)) \
               (fn (r k) ((ref-get r) k)))";
    knot_refused(pre, "r");
}

#[test]
fn a_ref_of_a_function_inside_a_data_argument_keeps_the_claims_div() {
    let pre = "(data Wrap (W (Ref (-> Int (! [st] Int)))))\n\
               (data Deep (D Int Wrap))\n\
               (def h : (-> Deep Int (! [st div] Int)) \
                 (fn (w k) (match w ((D _ (W r)) ((ref-get r) k)))))";
    knot_refused(pre, "(D 0 (W r))");
}

/// A data type's parameter is the cell's contents: `(Box (-> …))` holds a function.
#[test]
fn a_data_parameter_in_a_cell_holding_a_function_keeps_the_claims_div() {
    let pre = "(data (Box a) (B (Ref a)))\n\
               (def h : (-> (Box (-> Int (! [st] Int))) Int (! [st div] Int)) \
                 (fn (b k) (match b ((B r) ((ref-get r) k)))))";
    knot_refused(pre, "(B r)");
}

#[test]
fn a_function_read_from_an_array_chan_mutex_or_task_argument_keeps_the_claims_div() {
    let pre = "(def ha : (-> (Array (-> Int (! [st exn] Int))) Int (! [st exn div] Int)) \
                 (fn (a k) ((array-get 0 a) k)))\n\
               (def hc : (-> (Chan (-> Int (! [exn async] Int))) Int (! [exn async div] Int)) \
                 (fn (c k) (match (recv c) ((Some f) (f k)) ((None) k))))\n\
               (def hm : (-> (Mutex (-> Int (! [exn async] Int))) Int (! [exn async div] Int)) \
                 (fn (m k) ((with-mutex (fn (f) (Pair f f)) m) k)))\n\
               (def ht : (-> (Task (-> Int (! [exn async] Int))) Int (! [exn async div] Int)) \
                 (fn (t k) ((await t) k)))";
    for n in ["ha", "hc", "hm", "ht"] {
        let t = seen(pre, &["ha", "hc", "hm", "ht"], n);
        assert!(t.ends_with("] Int))") && t.contains("div"), "{n}: {t}");
    }
}

/// A type variable in a cell may be a function: `h` can hand what it reads to a callback that
/// calls it, so the claim removes nothing for `(Ref a)` either.
#[test]
fn a_type_variable_in_a_cell_keeps_the_claims_div() {
    let pre = "(def h (fn (r g) (g (ref-get r))))";
    assert_eq!(seen(pre, &["h"], "h"), seen(pre, &[], "h"));
    assert!(seen(pre, &[], "h").contains("div"));
}

/// A cell `h` hands to a callback holds a function too: the callback can store a closure
/// that calls `h`, which `h` then reads.
#[test]
fn a_cell_passed_to_a_callback_keeps_the_claims_div() {
    let pre = "(def h (fn (g k) (let ((r (ref (fn (x) x))) (u (g r))) ((ref-get r) k))))";
    assert_eq!(seen(pre, &["h"], "h"), seen(pre, &[], "h"));
    assert!(seen(pre, &[], "h").contains("div"));
}

/// Cells of plain data keep the claim, inside a data type too.
#[test]
fn a_cell_of_plain_data_keeps_the_claim() {
    let pre = "(data (Box a) (B (Ref a)))\n\
               (def h : (-> (Ref Int) (Box Int) (Array (Pair Int Bool)) Int (! [st div] Int)) \
                 (fn (r b a k) (if (<= k 0) (ref-get r) (h r b a (- k 1)))))";
    assert_eq!(
        seen(pre, &["h"], "h"),
        "(-> (Ref Int) (Box Int) (Array (Pair Int Bool)) Int (! [st] Int))"
    );
}

#[test]
fn a_claim_that_removes_nothing_for_a_cell_says_so_when_refused() {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    // A helper reads the cell, so `h`'s own body reads nothing.
    let pre = "(def rd : (-> (Ref (-> Int (! [st] Int))) Int (! [st div] Int)) \
                 (fn (r k) ((ref-get r) k)))\n\
               (def h : (-> (Ref (-> Int (! [st] Int))) Int (! [st div] Int)) \
               (fn (r k) (rd r k)))";
    let env = check_program(&env, &parse_program(pre).unwrap())
        .unwrap()
        .env;
    let src = "(def bad : (-> Int (! [st] Int)) \
               (fn (k) (let ((r (ref (fn (x) x)))) (h r k))))";
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:#?}");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "`h` is assumed total, but the claim removes nothing: what it is given (a parameter, \
             a callback's argument or result, an operation's result) may hold a mutable cell \
             (Ref, Array, Chan, Mutex or Task) that may contain a function, and a function read \
             from it may call back into `h`; add div to the enclosing annotation's row"
        )
    );
}

#[test]
fn a_claim_in_the_same_batch_keeps_div_for_a_cell_in_a_data_argument() {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let src = "(data (Box a) (B (Ref a)))\n\
               (def h : (-> (Box (-> Int (! [st] Int))) Int (! [st div] Int)) \
                 (fn (b k) (match b ((B r) ((ref-get r) k)))))\n\
               (def kn (fn (k) (let ((r (ref (fn (x) (+ x 1)))) \
                                     (u (ref-set! (fn (x) (h (B r) x)) r))) \
                                 (h (B r) k))))";
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:#?}");
}

/// A cell of a type variable that `h` does not hand on keeps the claim (`h` reading it
/// itself would keep `div` anyway, as a heap read of its own); one it hands on, to a callback
/// or in its result, does not.
#[test]
fn a_type_variable_in_a_cell_keeps_the_claim_when_nothing_takes_it() {
    let pre = "(data (List a) (Nil) (Cons a (List a)))\n\
               (def h : (forall (a) (-> (Array a) Int (! [st exn div] Int))) \
                 (fn (xs i) (if (<= i 0) (array-length xs) (h xs (- i 1)))))\n\
               (def hl : (forall (a) (-> (Array a) (List (-> a Int)) Int (! [st exn div] Int))) \
                 (fn (xs fs i) (match fs ((Nil) i) ((Cons f _) (f (array-get i xs))))))\n\
               (def hr : (forall (a) (-> (Array a) Int (! [st exn div] (List a)))) \
                 (fn (xs i) (if (<= i 0) (Nil) (Cons (array-get i xs) (hr xs (- i 1))))))";
    let all = ["h", "hl", "hr"];
    assert_eq!(
        seen(pre, &all, "h"),
        "(forall (a) (-> (Array a) Int (! [st exn] Int)))"
    );
    assert_eq!(seen(pre, &all, "hl"), seen(pre, &[], "hl"));
    assert_eq!(seen(pre, &all, "hr"), seen(pre, &[], "hr"));
}

/// `h` hands back what it reads from the cell: the caller calls it with no read of its own,
/// so `h`'s read is the only `div` there is.
#[test]
fn a_function_returned_from_a_ref_argument_keeps_the_claims_div() {
    let pre = "(def h : (forall (a) (-> (Ref a) Int (! [st div] a))) \
               (fn (r k) (if (<= k 0) (ref-get r) (h r (- k 1)))))";
    assert_eq!(
        after(
            pre,
            &["h"],
            "(def kn (fn (k) (let ((r (ref (fn (x) (+ x 1)))) \
                                   (u (ref-set! (fn (x) ((h r 0) x)) r))) \
                               ((h r 0) k))))"
        ),
        pairs(&[("kn", "(-> Int (! [st div] Int))")])
    );
}

/// An operation can hand `h` a cell of a function too: its handler is the caller's, which may
/// have stored a closure that calls `h`.
#[test]
fn a_cell_of_a_function_from_an_operation_keeps_the_claims_div() {
    let pre = "(effect (Cell a) (get-cell : (-> (Ref a))))\n\
               (def h : (-> Int (! [st div (Cell (-> Int (! [st] Int)))] Int)) \
                 (fn (k) ((ref-get (get-cell)) k)))\n\
               (def hp : (-> Int (! [st div (Cell Int)] Int)) \
                 (fn (k) (if (<= k 0) (ref-get (get-cell)) (hp (- k 1)))))";
    assert_eq!(
        seen(pre, &["h", "hp"], "h"),
        "(-> Int (! [st div (Cell (-> Int (! [st] Int)))] Int))"
    );
    assert_eq!(
        seen(pre, &["h", "hp"], "hp"),
        "(-> Int (! [st (Cell Int)] Int))"
    );
}

/// A function an operation hands `h` has every built-in label, `div` included: the handler
/// may give it one that loops, and the claim cannot route that `div` to the caller.
#[test]
fn a_function_from_an_operation_keeps_the_claims_div() {
    let pre = "(effect Get (get-fn : (-> (-> Int Int))))\n\
               (def h (fn (k) ((get-fn) k)))";
    assert_eq!(seen(pre, &["h"], "h"), seen(pre, &[], "h"));
    assert!(seen(pre, &[], "h").contains("div"));
}

/// `h` reads a function out of a cell it holds itself (a global, or a ref its definition
/// captured): a caller can fill it with a closure that calls `h`, so the claim removes
/// nothing. One that reads only an Int keeps the claim.
#[test]
fn a_function_read_from_a_cell_of_its_own_keeps_the_claims_div() {
    let pre = "(def cell : (Ref (-> Int (! [st] Int))) (ref (fn (x) (+ x 1))))\n\
               (def h : (-> Int (! [st div] Int)) (fn (k) ((ref-get cell) k)))\n\
               (def hk : (-> (Option (-> Int (! [st] Int))) Int (! [st div] Int)) \
                 (let ((c (ref (fn (x) x)))) \
                   (fn (o k) (match o ((Some f) (let ((u (ref-set! f c))) k)) \
                                      ((None) ((ref-get c) k))))))\n\
               (def count : (Ref Int) (ref 0))\n\
               (def hc : (-> Int (! [st div] Int)) \
                 (fn (k) (if (<= k 0) (ref-get count) (hc (- k 1)))))";
    let all = ["h", "hk", "hc"];
    assert_eq!(seen(pre, &all, "h"), "(-> Int (! [st div] Int))");
    assert_eq!(seen(pre, &all, "hc"), "(-> Int (! [st] Int))");
    let mut env = Env::new();
    for n in all {
        env.assumed.insert(n.into());
    }
    let env = check_program(&env, &parse_program(pre).unwrap())
        .unwrap()
        .env;
    // The knots: a closure that calls `h` (or `hk`) no longer fits the cell's row.
    for src in [
        "(def kn (fn (k) (let ((u (ref-set! (fn (x) (h x)) cell))) (h k))))",
        "(def kk (fn (k) (let ((u (hk (Some (fn (x) (hk (None) x))) 0))) (hk (None) k))))",
    ] {
        let ds = check_program(&env, &parse_program(src).unwrap())
            .err()
            .unwrap_or_else(|| panic!("{src}: accepted"));
        assert_eq!(ds[0].code, "type.effect_mismatch", "{src}: {ds:#?}");
    }
}

#[test]
fn a_heap_reader_of_its_own_says_so_when_refused() {
    let pre = "(def cell : (Ref (-> Int (! [st] Int))) (ref (fn (x) (+ x 1))))\n\
               (def h : (-> Int (! [st div] Int)) (fn (k) ((ref-get cell) k)))";
    let src = "(def bad : (-> Int (! [st] Int)) (fn (k) (h k)))";
    let mut env = Env::new();
    env.assumed.insert("h".into());
    // Stored first, and in one batch with the caller.
    let stored = check_program(&env, &parse_program(pre).unwrap())
        .unwrap()
        .env;
    for (env, src) in [(&stored, src.to_string()), (&env, format!("{pre}\n{src}"))] {
        let ds = check_program(env, &parse_program(&src).unwrap())
            .err()
            .unwrap_or_else(|| panic!("{src}: accepted"));
        assert_eq!(
            ds[0].hint.as_deref(),
            Some(
                "`h` is assumed total, but the claim removes nothing: its own body reads a \
                 function from a mutable cell (Ref, Array, Chan, Mutex or Task), which may call \
                 back into `h` through the cell; add div to the enclosing annotation's row"
            ),
            "{src}"
        );
    }
}
