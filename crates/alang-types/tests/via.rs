//! The data options' checks (L1): `generate-via` and `canonical-via` validation, and the
//! pseudo-constructor generation uses (A1, A2). Self-contained: a local list type, no std.

use alang_syntax::parse_program;
use alang_types::{Env, Ty, check_program, ctor_fields, generatable};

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
    let errs = check(src).unwrap_err();
    assert!(
        errs.iter()
            .any(|e| e == "type.bad_generate_via geo.T/generate-via"),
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
