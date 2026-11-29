//! The data options' checks (L1): `generate-via` and `canonical-via` validation, and the
//! pseudo-constructor generation uses (A1, A2). Self-contained: a local list type, no std.

use alang_syntax::parse_program;
use alang_types::{Env, Sizes, Ty, attach_via_ctors, check_program, ctor_fields, generatable};

const BAG: &str = "(data (L a) (N) (C a (L a)))
(def bag-of (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data (Bag a) (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (L a)))";

fn check_in(env: &Env, src: &str) -> Result<Env, Vec<alang_syntax::Diagnostic>> {
    check_program(env, &parse_program(src).unwrap()).map(|c| c.env)
}

fn check(src: &str) -> Result<Env, Vec<String>> {
    check_in(&Env::new(), src).map_err(|ds| {
        ds.into_iter()
            .map(|d| format!("{} {}", d.code, d.path.unwrap_or_default()))
            .collect()
    })
}

#[test]
fn valid_options_are_accepted_and_attach_a_pseudo_constructor() {
    let env = check(BAG).unwrap();
    let d = env.data("Bag").unwrap();
    assert!(d.opaque);
    assert_eq!(d.generate_via.as_deref(), Some("bag-of"));
    assert_eq!(d.canonical_via.as_deref(), Some("bag-items"));
    let c = d.via_ctor.as_ref().expect("a pseudo-constructor");
    assert_eq!(c.name, "bag-of");
    assert_eq!(c.type_name, "Bag");
    // Aligned by unification: (Bag Int) is generated from (L Int).
    let fs = ctor_fields(&env, c, &[Ty::int()]).unwrap();
    assert_eq!(fs, vec![Ty::app("L", vec![Ty::int()])]);
    assert!(generatable(&env, &[Ty::app("Bag", vec![Ty::int()])]).is_ok());
    // A type without options has none of this.
    let l = env.data("L").unwrap();
    assert!(!l.opaque && l.generate_via.is_none() && l.via_ctor.is_none());
}

#[test]
fn generation_uses_only_the_pseudo_constructor() {
    let env = check(BAG).unwrap();
    let sizes = alang_types::Sizes::new(&env, &[Ty::app("Bag", vec![Ty::int()])]);
    let usable = sizes.usable(&Ty::app("Bag", vec![Ty::int()]));
    let names: Vec<&str> = usable.iter().map(|(c, _)| c.name.as_str()).collect();
    assert_eq!(names, ["bag-of"]);
    let (base, _) = sizes.base(&Ty::app("Bag", vec![Ty::int()])).unwrap();
    assert_eq!(base.name, "bag-of");
}

#[test]
fn an_opaque_type_without_generate_via_cannot_be_generated() {
    let env = check("(data (L a) (N) (C a (L a)))\n(data Sealed (opaque) (S Int))").unwrap();
    let (i, why) = generatable(&env, &[Ty::con("Sealed")]).unwrap_err();
    assert_eq!(i, 0);
    assert!(
        why.contains("opaque") && why.contains("generate-via"),
        "{why}"
    );
    // Not opaque, no generate-via: its constructors generate it, as before.
    let env = check("(data Open (S Int))").unwrap();
    assert!(generatable(&env, &[Ty::con("Open")]).is_ok());
}

#[test]
fn bad_generate_via_is_refused() {
    for (defs, path) in [
        // Not a definition.
        ("(data T (generate-via nope) (T1 Int))", "T/generate-via"),
        // Wrong result type.
        (
            "(def mk (fn (n) n))\n(data T (generate-via mk) (T1 Int))",
            "T/generate-via",
        ),
        // Effects: io, and exn (`/`).
        (
            "(def mk (fn (n) (let ((u (println \"x\"))) (T1 n))))\n(data T (generate-via mk) (T1 Int))",
            "T/generate-via",
        ),
        (
            "(def mk (fn (n) (T1 (/ 10 n))))\n(data T (generate-via mk) (T1 Int))",
            "T/generate-via",
        ),
        // Not polymorphic in the parameter.
        (
            "(def mk (fn (n) (W (+ n 0))))\n(data (W a) (generate-via mk) (W a))",
            "W/generate-via",
        ),
        // R mentions T: mk : (-> (L T) T).
        (
            "(data (L a) (N) (C a (L a)))\n(def mk (fn (ts) (match ts ((N) (T1 0)) ((C t _) t))))\n(data T (generate-via mk) (T1 Int))",
            "T/generate-via",
        ),
        // R cannot be generated: mk : (-> (-> Int Int) T).
        (
            "(def mk (fn (f) (T1 (f 0))))\n(data T (generate-via mk) (T1 Int))",
            "T/generate-via",
        ),
        // Another namespace.
        (
            "(def other.mk (fn (n) (T1 n)))\n(data geo.T (generate-via other.mk) (T1 Int))",
            "geo.T/generate-via",
        ),
    ] {
        let errs = check(defs).unwrap_err();
        assert!(
            errs.iter()
                .any(|e| e == &format!("type.bad_generate_via {path}")),
            "{defs}: {errs:?}"
        );
    }
}

#[test]
fn generate_via_refusals_say_why() {
    for (defs, why) in [
        (
            "(data (L a) (N) (C a (L a)))\n(def mk (fn (ts) (match ts ((N) (T1 0)) ((C t _) t))))\n(data T (generate-via mk) (T1 Int))",
            "can hold a `T`",
        ),
        (
            "(def mk (fn (n) (T1 (/ 10 n))))\n(data T (generate-via mk) (T1 Int))",
            "which has effects",
        ),
        (
            "(def mk (fn (f) (T1 (f 0))))\n(data T (generate-via mk) (T1 Int))",
            "cannot be generated",
        ),
        (
            "(data T (generate-via nope) (T1 Int))",
            "no definition is named `nope`",
        ),
        (
            "(def other.mk (fn (n) (T1 n)))\n(data geo.T (generate-via other.mk) (T1 Int))",
            "outside",
        ),
    ] {
        let errs = check_in(&Env::new(), defs).unwrap_err();
        assert!(
            errs.iter()
                .any(|d| d.code == "type.bad_generate_via" && d.message.contains(why)),
            "{defs}: {errs:?}"
        );
    }
}

#[test]
fn via_functions_may_live_under_the_internal_namespace() {
    let src = "(data (geo.L a) (N) (C a (geo.L a)))
(def geo.internal.mk (fn (xs) (B xs)))
(def geo.internal.deep.items (fn (b) (match b ((B xs) xs))))
(data (geo.Bag a) (generate-via geo.internal.mk) (canonical-via geo.internal.deep.items) (B (geo.L a)))";
    check(src).unwrap();
    // A sibling namespace is not home.
    let src = "(def geo.sub.mk (fn (n) (T1 n)))\n(data geo.T (generate-via geo.sub.mk) (T1 Int))";
    let errs = check_in(&Env::new(), src).unwrap_err();
    assert!(
        errs.iter().any(|d| d.code == "type.bad_generate_via"
            && d.path.as_deref() == Some("geo.T/generate-via")
            && d.message.contains("outside")),
        "{errs:?}"
    );
}

#[test]
fn bad_canonical_via_is_refused() {
    for (defs, why) in [
        // C holds a function.
        (
            "(def g (fn (t) (match t ((T1 n) (fn (x) x)))))\n(data T (canonical-via g) (T1 Int))",
            "hold a function",
        ),
        // C is T.
        (
            "(def g (fn (t) (match t ((T1 n) t))))\n(data T (canonical-via g) (T1 Int))",
            "hold a `T`",
        ),
        // C holds T.
        (
            "(data (L a) (N) (C a (L a)))\n(def g (fn (t) (match t ((T1 n) (C t (N))))))\n(data T (canonical-via g) (T1 Int))",
            "hold a `T`",
        ),
        // The argument is not T.
        (
            "(def g (fn (n) n))\n(data T (canonical-via g) (T1 Int))",
            "it is (-> a a)",
        ),
        // Effects.
        (
            "(def g (fn (t) (match t ((T1 n) (let ((u (println \"x\"))) 1)))))\n(data T (canonical-via g) (T1 Int))",
            "effects",
        ),
        // Another namespace.
        (
            "(def other.g (fn (t) (match t ((T1 n) n))))\n(data T (canonical-via other.g) (T1 Int))",
            "outside",
        ),
    ] {
        let errs = check_in(&Env::new(), defs).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == "type.bad_canonical_via"
                && d.path.as_deref() == Some("T/canonical-via")
                && d.message.contains(why)),
            "{defs}: {errs:?}"
        );
    }
    // A valid one.
    check("(def g (fn (t) (match t ((T1 n) n))))\n(data T (canonical-via g) (T1 Int))").unwrap();
}

#[test]
fn messages_state_the_required_type_and_hints_name_the_fix() {
    let errs = check_in(
        &Env::new(),
        "(def mk (fn (n) n))\n(data (T a) (generate-via mk) (T1 a))",
    )
    .unwrap_err();
    let d = errs
        .iter()
        .find(|d| d.code == "type.bad_generate_via")
        .unwrap();
    assert!(d.message.contains("(-> R (T a))"), "{}", d.message);
    assert!(d.message.contains("it is (-> a a)"), "{}", d.message);
    assert!(d.hint.as_deref().is_some_and(|h| h.contains("mk")), "{d:?}");

    let errs = check_in(
        &Env::new(),
        "(def g (fn (t) t))\n(data T (canonical-via g) (T1 Int))",
    )
    .unwrap_err();
    let d = errs
        .iter()
        .find(|d| d.code == "type.bad_canonical_via")
        .unwrap();
    assert!(d.message.contains("(-> T C)"), "{}", d.message);
    assert!(d.hint.is_some(), "{d:?}");
}

#[test]
fn updating_a_via_function_is_validated_against_the_type() {
    // The store's `update` checks the new definition against an env without the old binding,
    // which is what this env is.
    let mut env = check(BAG).unwrap();
    env.globals.remove("bag-items");
    let errs = check_in(&env, "(def bag-items (fn (b) (fn (x) x)))").unwrap_err();
    assert!(
        errs.iter()
            .any(|d| d.code == "type.bad_canonical_via" && d.path.as_deref() == Some("bag-items")),
        "{errs:?}"
    );
    // A valid replacement passes.
    check_in(&env, "(def bag-items (fn (b) (match b ((Bag xs) xs))))").unwrap();
}

#[test]
fn a_transparent_type_with_generate_via_generates_only_through_it() {
    let env = check(
        "(data (L a) (N) (C a (L a)))\n(def mk (fn (xs) (W xs)))\n(data (W a) (generate-via mk) (W (L a)) (V a))",
    )
    .unwrap();
    let t = Ty::app("W", vec![Ty::int()]);
    let sizes = Sizes::new(&env, std::slice::from_ref(&t));
    let names: Vec<&str> = sizes
        .usable(&t)
        .iter()
        .map(|(c, _)| c.name.as_str())
        .collect();
    assert_eq!(names, ["mk"]);
}

#[test]
fn an_assume_total_generate_via_may_loop() {
    let src =
        "(def mk (fn (n) (if (< n 0) (T1 n) (mk (- n 1)))))\n(data T (generate-via mk) (T1 Int))";
    let errs = check_in(&Env::new(), src).unwrap_err();
    assert!(
        errs.iter()
            .any(|d| d.code == "type.bad_generate_via" && d.message.contains("effects")),
        "{errs:?}"
    );
    let mut env = Env::new();
    env.assumed.insert("mk".to_string());
    check_in(&env, src).unwrap();
}

#[test]
fn a_type_with_row_parameters_cannot_declare_via_options() {
    for (src, code, path) in [
        (
            "(def mk (fn (f) (H f)))\n(data (Handler e) (generate-via mk) (H (-> Int (! e Int))))",
            "type.bad_generate_via",
            "Handler/generate-via",
        ),
        (
            "(def g (fn (h) 0))\n(data (Handler e) (canonical-via g) (H (-> Int (! e Int))))",
            "type.bad_canonical_via",
            "Handler/canonical-via",
        ),
    ] {
        let errs = check_in(&Env::new(), src).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == code
                && d.path.as_deref() == Some(path)
                && d.message.contains("row parameters")),
            "{src}: {errs:?}"
        );
    }
}

#[test]
fn only_the_options_whose_function_the_batch_defines_are_checked_there() {
    // Without the type in the batch, an error is placed at the via function.
    let mut env = check(BAG).unwrap();
    env.globals.remove("bag-of");
    let errs = check_in(&env, "(def bag-of (fn (n) n))").unwrap_err();
    assert!(
        errs.iter()
            .any(|d| d.code == "type.bad_generate_via" && d.path.as_deref() == Some("bag-of")),
        "{errs:?}"
    );
    // Redefining only `bag-items` does not check `bag-of` (missing here) again.
    let mut env = check(BAG).unwrap();
    env.globals.remove("bag-of");
    env.globals.remove("bag-items");
    check_in(&env, "(def bag-items (fn (b) (match b ((Bag xs) xs))))").unwrap();
}

#[test]
fn an_unusable_generate_via_is_why_a_type_cannot_be_generated() {
    for src in [
        BAG,
        // Not opaque: the constructors do not stand in for a broken generate-via.
        "(data (L a) (N) (C a (L a)))\n(def bag-of (fn (xs) (Bag xs)))\n(data (Bag a) (generate-via bag-of) (Bag (L a)))",
    ] {
        let mut env = check(src).unwrap();
        env.globals.remove("bag-of");
        attach_via_ctors(&mut env);
        let (_, why) = generatable(&env, &[Ty::app("Bag", vec![Ty::int()])]).unwrap_err();
        assert_eq!(
            why,
            "`Bag`'s generate-via `bag-of` is not a usable definition"
        );
    }
}

#[test]
fn a_generate_via_whose_argument_cannot_be_generated_says_so() {
    // Validation refuses such a function; an env that has one anyway (say, an older image)
    // still explains itself.
    let env = check(BAG).unwrap();
    let mut env = check_in(&env, "(def bad-of (fn (f) (Bag (C (f 0) (N)))))").unwrap();
    if let Some(alang_types::TypeInfo::Data(d)) = env.types.get_mut("Bag") {
        d.generate_via = Some("bad-of".to_string());
    }
    attach_via_ctors(&mut env);
    let (_, why) = generatable(&env, &[Ty::app("Bag", vec![Ty::int()])]).unwrap_err();
    assert!(
        why.starts_with("`bad-of`'s argument (-> Int Int) cannot be generated"),
        "{why}"
    );
}

#[test]
fn an_alias_names_its_via_functions_in_its_own_namespace() {
    use alang_types::ViaRole;
    let env = check(
        "(data (aa.L a) (N) (C a (aa.L a)))\n(def aa.internal.of (fn (xs) (B xs)))\n\
         (data (aa.Bag a) (generate-via aa.internal.of) (B (aa.L a)))",
    )
    .unwrap();
    let d = env.data("aa.Bag").unwrap();
    let of = |key: &str| ViaRole::Generate.function_for(d, key);
    assert_eq!(of("aa.Bag").as_deref(), Some("aa.internal.of"));
    assert_eq!(of("bb.Bag").as_deref(), Some("bb.internal.of"));
    assert_eq!(of("Bag").as_deref(), Some("internal.of"));
    assert_eq!(ViaRole::Canonical.function_for(d, "bb.Bag"), None);
}

/// `mis-n`'s result is not `mis-of`'s argument, so `(mis-of (mis-n v))` does not check.
const MIS: &str = "(data (L a) (N) (C a (L a)))
(def mis-of (fn (xs) (Mis xs)))
(def mis-n (fn (m) (match m ((Mis xs) 0))))
(data Mis (opaque) (generate-via mis-of) (canonical-via mis-n) (Mis (L Int)))";

#[test]
fn canonical_via_must_return_what_generate_via_takes() {
    let errs = check_in(&Env::new(), MIS).unwrap_err();
    assert_eq!(errs.len(), 1, "{errs:?}");
    let d = &errs[0];
    assert_eq!(d.code, "type.bad_canonical_via");
    assert_eq!(d.path.as_deref(), Some("Mis/canonical-via"));
    assert!(
        d.message.contains(
            "`mis-n` is `Mis`'s canonical-via and `Mis` has generate-via `mis-of`, so its result must be `mis-of`'s argument type (L Int); it is Int"
        ),
        "{d:?}"
    );
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.contains("make `mis-n` return (L Int)"), "{hint}");
    // At the same type arguments: a parameterized pair that lines up passes.
    check(BAG).unwrap();
    // Only one of the two in the batch: the error is at that function.
    let ok = "(data (L a) (N) (C a (L a)))
(def mis-of (fn (xs) (Mis xs)))
(def mis-n (fn (m) (match m ((Mis xs) xs))))
(data Mis (opaque) (generate-via mis-of) (canonical-via mis-n) (Mis (L Int)))";
    for (f, src) in [
        ("mis-n", "(def mis-n (fn (m) (match m ((Mis xs) 0))))"),
        ("mis-of", "(def mis-of (fn (n) (Mis (C n (N)))))"),
    ] {
        let mut env = check(ok).unwrap();
        env.globals.remove(f);
        let errs = check_in(&env, src).unwrap_err();
        assert!(
            errs.iter()
                .any(|d| d.code == "type.bad_canonical_via" && d.path.as_deref() == Some(f)),
            "{f}: {errs:?}"
        );
    }
}

/// `Cb` holds a function; its canonical view, an Int, does not (decision B, Task 12b).
const CB: &str = "(def cb-id (fn (c) (match c ((Cb n _) n))))
(data Cb (canonical-via cb-id) (Cb Int (-> Int Int)))";

fn codes(src: &str) -> Vec<String> {
    match check(src) {
        Ok(_) => Vec::new(),
        Err(es) => es,
    }
}

#[test]
fn a_canonical_via_makes_structural_builtins_legal_at_a_type_holding_a_function() {
    for use_ in [
        "(def e (fn (a b) (eq a (the Cb b))))",
        "(def c (fn (a b) (compare a (the Cb b))))",
        "(def h (fn (a) (hash (the Cb a))))",
        "(def s (fn (a) (show (the Cb a))))",
        // A polymorphic eq-constrained function, at Cb.
        "(def same (fn (a b) (eq a b)))\n(def at (fn (x) (same (Cb 1 (fn (n) n)) x)))",
    ] {
        check(&format!("{CB}\n{use_}")).unwrap_or_else(|e| panic!("{use_}: {e:?}"));
    }
}

#[test]
fn without_a_canonical_via_a_type_holding_a_function_is_still_refused() {
    let src = "(data Cb (Cb Int (-> Int Int)))\n(def e (fn (a b) (eq a (the Cb b))))";
    let errs = check_in(&Env::new(), src).map(|_| ()).unwrap_err();
    let d = errs
        .iter()
        .find(|d| d.code == "type.not_first_order")
        .unwrap_or_else(|| panic!("{errs:?}"));
    assert!(
        d.hint
            .as_deref()
            .is_some_and(|h| h.contains("canonical-via")),
        "{d:?}"
    );
}

#[test]
fn a_canonical_view_that_holds_a_function_is_still_refused() {
    let errs = codes(
        "(def cb-f (fn (c) (match c ((Cb _ f) f))))
(data Cb (canonical-via cb-f) (Cb Int (-> Int Int)))",
    );
    assert_eq!(errs, ["type.bad_canonical_via Cb/canonical-via"]);
    // A function inside the view's data is found too.
    let errs = codes(
        "(data (L a) (N) (C a (L a)))
(def cb-fs (fn (c) (match c ((Cb _ f) (C f (N))))))
(data Cb (canonical-via cb-fs) (Cb Int (-> Int Int)))",
    );
    assert_eq!(errs, ["type.bad_canonical_via Cb/canonical-via"]);
}

/// The view may hold a type that has its own canonical-via: it is walked through that view,
/// which is checked the same way.
#[test]
fn a_canonical_view_may_hold_another_canonical_type() {
    check(&format!(
        "{CB}
(def w-cb (fn (w) (match w ((W c _) c))))
(data W (canonical-via w-cb) (W Cb (-> Int Int)))
(def e (fn (a b) (eq a (the W b))))"
    ))
    .unwrap();
}

#[test]
fn a_type_holding_a_canonical_type_is_structural_but_still_holds_a_function() {
    let env = check(&format!(
        "{CB}
(data U (U Cb Int))
(def e (fn (a b) (eq a (the U b))))
(def s (fn (a) (show (the U a))))"
    ))
    .unwrap();
    // `first_order` keeps meaning "holds no function": a heap read of a U may call one.
    assert!(!env.data("U").unwrap().first_order);
    assert!(!env.data("Cb").unwrap().first_order);
    // A function argument is still refused under a canonical type's parameter.
    let errs = codes(
        "(def p-n (fn (p) (match p ((P n _) n))))
(data (P a) (canonical-via p-n) (P Int a))
(def e (fn (a) (eq a (the (P (-> Int Int)) a))))",
    );
    assert!(
        errs.iter().any(|e| e.starts_with("type.not_first_order")),
        "{errs:?}"
    );
}

fn cycle_errors(env: &Env, src: &str) -> Vec<alang_syntax::Diagnostic> {
    check_in(env, src)
        .map(|_| ())
        .unwrap_err()
        .into_iter()
        .filter(|d| d.code == "type.bad_canonical_via")
        .collect()
}

/// Comparing a T compares its view, a U, which compares its view, a T, ...: the calls run one
/// after another, never nested, so nothing at run time stops them.
#[test]
fn canonical_views_may_not_cycle() {
    let errs = cycle_errors(
        &Env::new(),
        "(def t-u (fn (t) (match t ((T n) (U n)))))
(def u-t (fn (u) (match u ((U n) (T n)))))
(data T (canonical-via t-u) (T Int))
(data U (canonical-via u-t) (U Int))",
    );
    let at: Vec<_> = errs.iter().map(|d| d.path.as_deref().unwrap()).collect();
    assert_eq!(at, ["T/canonical-via", "U/canonical-via"], "{errs:?}");
    let t = &errs[0];
    assert!(
        t.message
            .contains("`T`'s canonical view reaches `T` again through `U`'s canonical-via"),
        "{}",
        t.message
    );
    assert!(
        t.hint.as_deref().is_some_and(|h| h.contains("`t-u`")),
        "{t:?}"
    );
    // Three types, and a view that reaches the next type inside a list.
    let errs = cycle_errors(
        &Env::new(),
        "(data (L a) (N) (C a (L a)))
(def a-b (fn (a) (match a ((A n) (C (B n) (N))))))
(def b-c (fn (b) (match b ((B n) (Cc n)))))
(def c-a (fn (c) (match c ((Cc n) (A n)))))
(data A (canonical-via a-b) (A Int))
(data B (canonical-via b-c) (B Int))
(data Cy (canonical-via c-a) (Cc Int))",
    );
    assert_eq!(errs.len(), 3, "{errs:?}");
    assert!(
        errs[0]
            .message
            .contains("reaches `A` again through `B`'s, then `Cy`'s canonical-via"),
        "{}",
        errs[0].message
    );
}

#[test]
fn an_update_that_closes_a_canonical_cycle_is_refused() {
    let mut env = check(
        "(def t-u (fn (t) (match t ((T n) n))))
(def u-t (fn (u) (match u ((U n) (T n)))))
(data T (canonical-via t-u) (T Int))
(data U (canonical-via u-t) (U Int))",
    )
    .unwrap();
    env.globals.remove("t-u");
    let errs = cycle_errors(&env, "(def t-u (fn (t) (match t ((T n) (U n)))))");
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].path.as_deref(), Some("t-u"));
    assert!(
        errs[0].message.contains("through `U`'s"),
        "{}",
        errs[0].message
    );
    // A view that leads to another canonical type without coming back is fine.
    check_in(&env, "(def t-u (fn (t) (match t ((T n) (Pair n n)))))").unwrap();
}

/// A canonical value's fields are never walked: comparing an `X` compares its view, an Int, so
/// the `Y` inside an `X` never leads back to `T` through `Y`'s view.
#[test]
fn a_view_through_a_canonical_type_follows_only_its_view() {
    check(
        "(def t-x (fn (t) (match t ((T n) (X (Y n))))))
(def x-n (fn (x) (match x ((X _) 0))))
(def y-t (fn (y) (match y ((Y n) (T n)))))
(data T (canonical-via t-x) (T Int))
(data X (canonical-via x-n) (X Y))
(data Y (canonical-via y-t) (Y Int))",
    )
    .unwrap();
}

/// A via name that names nothing stays as written; the hint names the definition in full, in
/// the type's namespace.
#[test]
fn a_missing_via_definition_is_hinted_by_its_full_name() {
    let errs = check_in(&Env::new(), "(data dd.T (generate-via nope) (T1 Int))").unwrap_err();
    let d = errs
        .iter()
        .find(|d| d.code == "type.bad_generate_via")
        .unwrap_or_else(|| panic!("{errs:?}"));
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.starts_with("define `dd.nope` in `dd`"), "{hint}");
    // A qualified name is kept.
    let errs = check_in(
        &Env::new(),
        "(data dd.T (generate-via dd.internal.nope) (T1 Int))",
    )
    .unwrap_err();
    let hint = errs[0].hint.as_deref().unwrap();
    assert!(hint.starts_with("define `dd.internal.nope` in"), "{hint}");
}
