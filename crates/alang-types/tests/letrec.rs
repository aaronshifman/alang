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
    // `ev`/`od` recurse on `(- n 1)`, which is not structural, so the call has `div`.
    assert_eq!(
        types(
            "(def ev10 (fn () (letrec ((ev (fn (n) (if (eq n 0) true (od (- n 1))))) \
                                       (od (fn (n) (if (eq n 0) false (ev (- n 1)))))) \
                                (ev 10))))"
        ),
        pairs(&[("ev10", "(-> Unit (! [div] Bool))")])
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

#[test]
fn structural_local_recursion_is_total() {
    let src = format!(
        "{LIST}(def len2 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (+ 1 (go r))))))) (go xs))))"
    );
    assert_eq!(types(&src)[0].1, "(forall (a) (-> (List a) Int))");
}

#[test]
fn mutual_structural_local_recursion_is_total() {
    let src = format!(
        "{LIST}(def alt (fn (xs) (letrec ((a (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (b r))))) \
                                          (b (fn (ys) (match ys ((Nil) 1) ((Cons _ r) (a r)))))) (a xs))))"
    );
    assert_eq!(types(&src)[0].1, "(forall (a) (-> (List a) Int))");
}

#[test]
fn non_structural_local_recursion_puts_div_in_its_callers() {
    assert_eq!(
        types(
            "(def down (fn (n) (letrec ((go (fn (k) (if (eq k 0) 0 (go (- k 1)))))) (go n))))\n\
               (def use (fn (n) (+ 1 (down n))))"
        ),
        pairs(&[
            ("down", "(-> Int (! [div] Int))"),
            ("use", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_local_member_used_as_a_value_may_diverge() {
    // Not a call: passing `go` on is never structural, as for a top-level member.
    let src = format!(
        "{LIST}(def ap (fn (f x) (f x)))\n\
         (def g (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (ap go r)))))) (go xs))))"
    );
    assert_eq!(types(&src)[1].1, "(forall (a) (-> (List a) (! [div] Int)))");
}

#[test]
fn a_closed_row_refuses_local_divergence_with_a_hint() {
    // The definition's row is closed: the call into the group is refused, saying why it has
    // `div` (the generic hint's assume-total cannot apply to a local function).
    let src = "(def down : (-> Int (! [] Int)) \
                 (fn (n) (letrec ((go (fn (k) (if (eq k 0) 0 (go (- k 1)))))) (go n))))";
    let d = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    assert_eq!(d[0].code, "type.effect_mismatch");
    assert_eq!(d[0].path.as_deref(), Some("down/body/fn-body/let-body"));
    assert_eq!(
        d[0].hint.as_deref(),
        Some(
            "`go` is a letrec function that may recurse forever, so calling it has `div`; \
             recurse structurally on a parameter, add div to the enclosing annotation's row, or \
             move `go` to a top-level definition and claim (assume-total go)"
        )
    );
    // The member's own row is closed: the recursive reference is refused, with the local hint.
    let src = "(def down2 (fn (n) (letrec ((go : (-> Int (! [] Int)) \
                                           (fn (k) (if (eq k 0) 0 (go (- k 1)))))) (go n))))";
    let d = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    assert_eq!(d[0].code, "type.effect_mismatch");
    assert_eq!(
        d[0].path.as_deref(),
        Some("down2/body/fn-body/bind[0]/fn-body/else/head")
    );
    assert!(
        d[0].hint
            .as_deref()
            .is_some_and(|h| h.starts_with("this reference to a letrec function")),
        "{:?}",
        d[0]
    );
}

#[test]
fn a_local_name_shadows_a_top_level_member() {
    // `go` inside the letrec is the local one; the top-level `go` is not recursive.
    assert_eq!(
        types(&format!(
            "{LIST}(def go (fn (n) n))\n\
             (def f (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (go r)))))) (go xs))))"
        ))[1]
            .1,
        "(forall (a) (-> (List a) Int))"
    );
}

#[test]
fn a_top_level_member_called_from_a_local_lambda_may_diverge() {
    // Inside a letrec member the call is under a lambda, so the top-level group's analysis
    // counts it as non-structural, as for any nested `fn`.
    let src = format!(
        "{LIST}(def walk (fn (xs) (match xs ((Nil) 0) \
                  ((Cons _ r) (letrec ((h (fn (u) (walk r)))) (h 0))))))"
    );
    assert_eq!(types(&src)[0].1, "(forall (a) (-> (List a) (! [div] Int)))");
}

#[test]
fn a_nested_group_is_analysed_on_its_own() {
    // The outer `go` recurses structurally; the inner `dn` does not, so only calling `dn` adds
    // `div`.
    let src = format!(
        "{LIST}(def n1 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) \
                   ((Cons _ r) (+ (go r) (letrec ((dn (fn (k) (if (eq k 0) 0 (dn (- k 1)))))) \
                                          (dn 3)))))))) \
                 (go xs))))\n\
         (def n2 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) \
                   ((Cons _ r) (+ (go r) (letrec ((dn (fn (k) (if (eq k 0) 0 (dn (- k 1)))))) \
                                          0))))))) \
                 (go xs))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("n1", "(forall (a) (-> (List a) (! [div] Int)))"),
            ("n2", "(forall (a) (-> (List a) Int))"),
        ])
    );
}

#[test]
fn an_inner_member_shadowing_an_outer_one_is_analysed_on_its_own() {
    // Inner non-structural `go` under a structural outer `go`: the inner one is never called,
    // and its recursion is not the outer group's.
    let src = format!(
        "{LIST}(def s1 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (go r)))))) \
                 (+ (go xs) (letrec ((go (fn (k) (if (eq k 0) 0 (go (- k 1)))))) 0)))))\n\
         (def s2 (fn (n) (letrec ((go (fn (k) (if (eq k 0) 0 (go (- k 1)))))) \
                 (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (go r)))))) \
                   (go (Cons n (Nil)))))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("s1", "(forall (a) (-> (List a) Int))"),
            ("s2", "(forall (a) (-> a Int))"),
        ])
    );
}

fn hint_of(src: &str) -> (String, String, String) {
    let d = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    (
        d[0].code.clone(),
        d[0].path.clone().unwrap_or_default(),
        d[0].hint.clone().unwrap_or_default(),
    )
}

#[test]
fn the_letrec_hint_is_absent_when_div_is_allowed() {
    // Only `io` is refused; the member's `div` is fine here.
    let (code, _, hint) = hint_of(
        "(def bye : (-> Int (! [io] Int)) (fn (x) x))\n\
         (def f : (-> Int (! [div] Int)) \
           (fn (n) (letrec ((go (fn (k) (if (eq k 0) (bye 0) (go (- k 1)))))) (go n))))",
    );
    assert_eq!(code, "type.effect_mismatch");
    assert!(!hint.contains("letrec function"), "{hint}");
}

#[test]
fn the_letrec_hint_is_absent_when_the_member_does_not_recurse() {
    // `h`'s `div` comes from the top-level `down`: the generic hint (assume-total) applies.
    let (code, _, hint) = hint_of(
        "(def down (fn (n) (if (eq n 0) 0 (down (- n 1)))))\n\
         (def g : (-> Int (! [] Int)) (fn (n) (letrec ((h (fn (k) (down k)))) (h n))))",
    );
    assert_eq!(code, "type.effect_mismatch");
    assert!(!hint.contains("letrec function"), "{hint}");
    assert!(hint.contains("(assume-total NAME)"), "{hint}");
}

#[test]
fn the_letrec_hint_adds_to_the_generic_one_when_more_is_refused() {
    // `[io div]` refused: the advice about io stays, and the letrec sentence follows.
    let (code, path, hint) = hint_of(
        "(def bye : (-> Int (! [io] Int)) (fn (x) x))\n\
         (def f : (-> Int (! [] Int)) \
           (fn (n) (letrec ((go (fn (k) (if (eq k 0) (bye 0) (go (- k 1)))))) (go n))))",
    );
    assert_eq!(code, "type.effect_mismatch");
    assert_eq!(path, "f/body/fn-body/let-body");
    assert!(
        hint.starts_with("add the effects to the enclosing annotation's row"),
        "{hint}"
    );
    assert!(
        hint.ends_with(
            "; `go` is a letrec function that may recurse forever, so calling it has `div`; \
             recurse structurally on a parameter, add div to the enclosing annotation's row, or \
             move `go` to a top-level definition and claim (assume-total go)"
        ),
        "{hint}"
    );
}

#[test]
fn a_let_that_names_itself_hints_letrec() {
    let src = "(def f (fn (n) (let ((go (fn (k) (go k)))) (go n))))";
    let ds = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "a let binding can't see itself; for a recursive local function use \
             (letrec ((go (fn …))) …)"
        )
    );
    // Another unknown name in a let value keeps its usual hint.
    let src = "(def g (fn (n) (let ((go (fn (k) (gox k)))) (go n))))";
    let ds = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    assert_ne!(
        ds[0].hint.as_deref().unwrap_or(""),
        "a let binding can't see itself; for a recursive local function use \
         (letrec ((go (fn …))) …)"
    );
    // A value that isn't a function can't be a letrec member: the hint says to rename.
    for src in [
        "(def h (fn (n) (let ((x (+ x 1))) x)))",
        "(def h (fn (n) (let ((x (the Int (+ x 1)))) x)))",
    ] {
        let ds = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
        assert_eq!(ds[0].code, "resolve.unknown_var", "{src}");
        assert_eq!(
            ds[0].hint.as_deref(),
            Some("a let binding can't see itself; bind the earlier value under another name"),
            "{src}"
        );
    }
}

/// `h` calls its argument, whose row may have `div`; `(assume-total h)` takes its own `div` off
/// its result, and a `div` in an argument's row reaches the call through `e`.
const H: &str = "(def h : (forall (e) (-> (-> Int (! [div | e] Int)) Int (! [div | e] Int))) \
                 (fn (f k) (f k)))";

/// The types of `src`'s definitions, checked after `H` with `h` assumed total.
fn after_assumed_h(src: &str) -> Vec<(String, String)> {
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(H).unwrap()).unwrap().env;
    check_program(&env, &parse_program(src).unwrap())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

#[test]
fn an_assumed_total_callee_does_not_absorb_a_local_groups_div() {
    // At top level, `bad`'s own recursion through `h` keeps `div`.
    assert_eq!(
        after_assumed_h("(def bad (fn (k) (h (fn (x) (+ 1 (bad x))) k)))"),
        pairs(&[("bad", "(-> Int (! [div] Int))")])
    );
    // A local group's `div` reaches its owner however the group is reached: `assume-total h`
    // does not cover `go` (LR1 §2), and an argument's `div` flows out of `h`'s call. Each of
    // these loops when called.
    for src in [
        // A member called in a lambda passed to `h`.
        "(def bad (fn (k) (letrec ((go (fn (x) (+ 1 (go x))))) (h (fn (y) (go y)) k))))",
        // The same lambda bound by a `let` first, or returned by the group.
        "(def bad (fn (k) (letrec ((go (fn (x) (+ 1 (go x))))) (let ((f (fn (y) (go y)))) (h f k)))))",
        "(def bad (fn (k) (let ((r (letrec ((go (fn (x) (+ 1 (go x))))) (fn (y) (go y))))) (h r k))))",
        // A value definition whose group is used by the function it evaluates to.
        "(def bad (letrec ((go (fn (x) (+ 1 (go x))))) (fn (k) (h (fn (y) (go y)) k))))",
        // A member whose own arrow gets another member's `div` through `h`, passed to `h`.
        "(def bad (fn (k) (letrec ((a (fn (x) (h (fn (y) (b y)) x))) (b (fn (n) (+ 1 (b n))))) \
                          (h a k))))",
        // A member passed to `h` itself.
        "(def bad (fn (k) (letrec ((go (fn (x) (h go x)))) (h go k))))",
        // The whole group inside a lambda passed to `h`.
        "(def bad (fn (k) (h (fn (x) (letrec ((go (fn (y) (+ 1 (go y))))) (go x))) k)))",
        "(def bad (fn (k) (h (fn (x) (letrec ((go (fn (y) (h (fn (z) (go z)) y)))) (go x))) k)))",
    ] {
        assert_eq!(
            after_assumed_h(src),
            pairs(&[("bad", "(-> Int (! [div] Int))")]),
            "{src}"
        );
    }
    // A member annotated pure whose own recursion goes through `h` is refused: the lambda's
    // `div` reaches `h`'s call, inside `go`.
    let src = "(def bad (fn (k) (letrec ((go : (-> Int (! [] Int)) \
                                       (fn (x) (h (fn (y) (+ 1 (go y))) x)))) (go k))))";
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(H).unwrap()).unwrap().env;
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    assert_eq!(
        (ds[0].code.as_str(), ds[0].path.as_deref()),
        (
            "type.effect_mismatch",
            Some("bad/body/fn-body/bind[0]/fn-body")
        )
    );
    // Quoted code keeps its groups' `div` on its own spine: it runs where it is spliced in.
    assert_eq!(
        after_assumed_h(
            "(def q (fn (u) (quote (fn (k) (letrec ((go (fn (x) (+ 1 (go x))))) \
                                                (h (fn (y) (go y)) k))))))"
        ),
        pairs(&[("q", "(forall (a) (-> a (Code (-> Int (! [div] Int)))))")])
    );
}

#[test]
fn a_local_groups_div_refused_at_an_assumed_total_call_says_why() {
    let src = "(def bad : (-> Int (! [] Int)) \
               (fn (k) (letrec ((go (fn (x) (+ 1 (go x))))) (h (fn (y) (go y)) k))))";
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(H).unwrap()).unwrap().env;
    let ds = check_program(&env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: accepted"));
    // The lambda's `div` reaches `h`'s call (the claim covers `h`, not its arguments).
    assert_eq!(
        (ds[0].code.as_str(), ds[0].path.as_deref()),
        ("type.effect_mismatch", Some("bad/body/fn-body/let-body"))
    );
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
fn a_local_groups_div_stays_where_it_was_when_nothing_absorbs_it() {
    let src = format!(
        "{LIST}(def len-via-h (fn (xs) (letrec ((len (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))) \
                                   (h (fn (y) (len xs)) 0))))\n\
         (def unused (fn (k) (letrec ((go (fn (n) (go n)))) k)))\n\
         (def mk (fn (k) (fn (x) (letrec ((go (fn (n) (if (<= n 0) k (go (- n 1)))))) (go x)))))\n\
         (def cnt (letrec ((go (fn (n) (if (<= n 0) 0 (go (- n 1)))))) (fn (k) (go k))))"
    );
    assert_eq!(
        after_assumed_h(&src),
        pairs(&[
            ("len-via-h", "(forall (a) (-> (List a) Int))"),
            ("unused", "(forall (a) (-> a a))"),
            ("mk", "(forall (a) (-> a Int (! [div] a)))"),
            ("cnt", "(-> Int (! [div] Int))"),
        ])
    );
}

#[test]
fn a_returned_member_keeps_its_div_on_its_own_arrow() {
    // `b`'s `div` reaches `a`'s own arrow through `h`'s call, so returning `a` costs nothing
    // more: building the group runs none of it, neither for a function's outer arrow nor for a
    // value definition's evaluation.
    let group = "(letrec ((a (fn (x) (h (fn (y) (b y)) x))) (b (fn (n) (+ 1 (b n))))) a)";
    assert_eq!(
        after_assumed_h(&format!("(def pa (fn (k) {group}))")),
        pairs(&[("pa", "(forall (a) (-> a Int (! [div] Int)))")])
    );
    let mut env = Env::new();
    env.assumed.insert("h".into());
    let env = check_program(&env, &parse_program(H).unwrap()).unwrap().env;
    let c = check_program(&env, &parse_program(&format!("(def pc {group})")).unwrap())
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        type_text(&c.defs[0].scheme.to_surface()),
        "(-> Int (! [div] Int))"
    );
    assert!(!c.defs[0].effects.contains(Labels::DIV));
}
