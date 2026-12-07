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
fn an_argument_inside_data_or_a_callback_of_a_callback_lets_div_through() {
    let pre = format!(
        "(data (List a) (Nil) (Cons a (List a)))\n{D}\n\
         (def hl : (forall (e) (-> (List (-> Int (! [div | e] Int))) Int (! [div | e] Int))) \
            (fn (fs k) (match fs ((Nil) k) ((Cons f _) (f k)))))\n\
         (def hh : (forall (e) (-> (-> (-> Int (! [div | e] Int)) (! [div | e] Int)) (! [div | e] Int))) \
            (fn (g) (g (fn (x) x))))"
    );
    assert_eq!(
        after(
            &pre,
            &["hl", "hh"],
            "(def bad1 (fn (k) (hl (Cons d (Nil)) k)))\n\
             (def ok1 (fn (k) (hl (Cons inc (Nil)) k)))\n\
             (def bad2 (fn (k) (hh (fn (f) (d k)))))\n\
             (def ok2 (fn (k) (hh (fn (f) k))))\n\
             (def calls (fn (k) (hh (fn (f) (f k)))))"
        ),
        pairs(&[
            ("bad1", "(-> Int (! [div] Int))"),
            ("ok1", "(-> Int Int)"),
            ("bad2", "(forall (a) (-> a (! [div] Int)))"),
            ("ok2", "(-> Int Int)"),
            // `hh` says the function it passes may diverge, so calling it may.
            ("calls", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_closed_div_row_on_an_argument_keeps_the_claims_div() {
    // `h3`'s argument row names no variable to carry its `div` to the caller: the claim cannot
    // tell the argument's divergence from `h3`'s own, so `div` stays.
    let h3 = "(def h3 : (-> (-> Int (! [div] Int)) Int (! [div] Int)) (fn (f k) (f k)))";
    let pre = format!("{h3}\n{D}");
    assert_eq!(
        after(
            &pre,
            &["h3"],
            "(def bad (fn (k) (h3 d k)))\n(def lam (fn (k) (h3 (fn (y) (+ y 1)) k)))"
        ),
        pairs(&[
            ("bad", "(-> Int (! [div] Int))"),
            ("lam", "(-> Int (! [div] Int))"),
        ])
    );
}
