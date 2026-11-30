//! Opaque types (L1): the constructor scope rule (A9), and the data options' store side (A1):
//! `ls`, renames, and dropping check results a via function's move made stale.

use alang_store::{CheckRecord, Codebase, Hash, Kind, MemberRef};
use alang_syntax::{Directives, parse_expr};

const GEO: &str = "(namespace geo)
(def shape-of (fn (r) (Circle r)))
(def radius (fn (s) (match s ((Circle r) r))))
(data Shape (opaque) (generate-via shape-of) (Circle Int))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(GEO).unwrap();
    c
}

fn in_ns(ns: &str) -> Directives {
    Directives {
        namespace: Some(ns.to_string()),
        uses: Vec::new(),
    }
}

#[test]
fn constructors_are_refused_outside_the_namespace() {
    let mut c = cb();
    for src in [
        "(def mk (geo.Circle 1))",                       // expression
        "(def r (fn (s) (match s ((geo.Circle x) x))))", // pattern
        "(namespace geo.sub)\n(def mk (Circle 1))",      // a sub-namespace that is not internal
        "(def geo2.mk (geo.Circle 1))",                  // the binder's namespace counts
        "(def geo.internalx.mk (geo.Circle 1))",         // not `geo.internal`
        "(def size (fn (s) (geo.radius s)))\n\
         (spec size : (-> geo.Shape Int) (prop p (fn (n) (eq (size (geo.Circle n)) n))))",
        "(law circle-law (fn (n) (eq (geo.radius (geo.Circle n)) n)))",
    ] {
        let ds = c.define(src).unwrap_err();
        assert_eq!(ds[0].code, "resolve.opaque_ctor", "{src}: {ds:?}");
        assert!(
            ds[0].message.contains("geo.Shape"),
            "{src}: {}",
            ds[0].message
        );
        let hint = ds[0].hint.clone().unwrap();
        assert!(
            hint.contains("geo.shape-of"),
            "{src}: the API is hinted: {hint}"
        );
    }
    let cx = c.eval_context().unwrap();
    let e = parse_expr("(geo.Circle 1)").unwrap();
    let ds = cx.resolve_expr(&Directives::default(), &e).unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor");
    // `eval` resolves in its directive namespace.
    let e = parse_expr("(Circle 1)").unwrap();
    cx.resolve_expr(&in_ns("geo"), &e).unwrap();
    cx.resolve_expr(&in_ns("geo.internal.x"), &e).unwrap();
    assert!(cx.resolve_expr(&in_ns("geo.sub"), &e).is_err());
}

#[test]
fn constructors_are_allowed_in_the_namespace_and_its_internal_ones() {
    let mut c = cb();
    c.define("(namespace geo)\n(def unit-circle (Circle 1))")
        .unwrap();
    c.define("(namespace geo.internal)\n(def big (Circle 100))")
        .unwrap();
    c.define("(namespace geo.internal.deep)\n(def r (fn (s) (match s ((Circle x) x))))")
        .unwrap();
    c.define("(def geo.two (geo.Circle 2))").unwrap(); // the binder's namespace counts (A9)
    // A spec's namespace is its target's.
    c.define("(spec geo.radius : (-> geo.Shape Int) (prop p (fn (n) (eq (geo.radius (geo.Circle n)) n))))")
        .unwrap();
    // The type name stays public.
    c.define("(def area : (-> geo.Shape Int) (fn (s) (geo.radius s)))")
        .unwrap();
}

#[test]
fn the_hint_lists_the_types_api() {
    let mut c = cb();
    c.define(
        "(namespace geo)\n(def small (Circle 1))\n(def grow (fn (s) (Circle (+ 1 (radius s)))))\n\
         (def internal.raw (fn (n) (Circle n)))",
    )
    .unwrap();
    let ds = c.define("(def mk (geo.Circle 1))").unwrap_err();
    let hint = ds[0].hint.clone().unwrap();
    // generate-via first, then the namespace's functions that return the type, sorted;
    // `radius` returns an Int and `internal.raw` is private.
    assert_eq!(
        hint,
        "build `geo.Shape` with `geo.shape-of`, `geo.grow` or `geo.small`, and take it apart \
         with the other definitions in `geo`"
    );
}

#[test]
fn the_hint_names_at_most_six_builders() {
    let mut c = cb();
    let defs: String = (1..=8)
        .map(|i| format!("(def s{i} (Circle {i}))\n"))
        .collect();
    c.define(&format!("(namespace geo)\n{defs}")).unwrap();
    let ds = c.define("(def mk (geo.Circle 1))").unwrap_err();
    assert_eq!(
        ds[0].hint.as_deref().unwrap(),
        "build `geo.Shape` with `geo.shape-of`, `geo.s1`, `geo.s2`, `geo.s3`, `geo.s4` or \
         `geo.s5`, and take it apart with the other definitions in `geo`"
    );
}

#[test]
fn a_type_with_no_builders_is_hinted_at_its_namespace() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data sq.Sq (opaque) (Sq Int))").unwrap();
    let ds = c.define("(def mk (sq.Sq 1))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    assert_eq!(
        ds[0].hint.as_deref().unwrap(),
        "build and take apart `sq.Sq` with the definitions in `sq`"
    );
    // A root type: only root code (and `internal…`) may use its constructors.
    c.define("(data Rt (opaque) (Rt Int))").unwrap();
    c.define("(namespace internal.x)\n(def ok (Rt 1))").unwrap();
    let ds = c.define("(def app.mk (Rt 1))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    assert!(
        ds[0].message.contains("the root namespace"),
        "{}",
        ds[0].message
    );
    assert_eq!(
        ds[0].hint.as_deref().unwrap(),
        "build and take apart `Rt` with the definitions in the root namespace"
    );
}

#[test]
fn a_batch_that_makes_a_type_not_opaque_may_use_its_constructors() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data sq.Sq (opaque) (Sq Int))").unwrap();
    // The batch's declaration, not the stored one, says whether `sq.Sq` is opaque: the use is
    // resolved, and the batch is refused only for redefining the type.
    let ds = c
        .define("(data sq.Sq (Sq Int))\n(def mk (sq.Sq 1))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists", "{ds:?}");
    c.update("sq.Sq", "(data Sq (Sq Int))").unwrap();
    c.define("(def mk (sq.Sq 1))").unwrap();
}

#[test]
fn an_opaque_type_declared_in_the_batch_counts() {
    let mut c = Codebase::open_in_memory().unwrap();
    let ds = c
        .define("(data sq.Sq (opaque) (Sq Int))\n(def mk (sq.Sq 1))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    c.define("(data sq.Sq (opaque) (Sq Int))\n(def sq.mk (sq.Sq 1))")
        .unwrap();
}

#[test]
fn an_update_outside_the_namespace_is_refused() {
    let mut c = cb();
    c.define("(def mk 1)").unwrap();
    let ds = c.update("mk", "(def mk (geo.Circle 1))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    c.define("(namespace geo)\n(def one 1)").unwrap();
    c.update("geo.one", "(def one (Circle 1))").unwrap();
}

#[test]
fn ls_shows_the_options() {
    let c = cb();
    let it = c
        .ls("geo.")
        .unwrap()
        .into_iter()
        .find(|i| i.name == "geo.Shape")
        .unwrap();
    assert_eq!(it.type_text, "geo.Shape (opaque) (generate-via shape-of)");
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace m)\n(def internal.mk (fn (xs) (M xs)))\n(def un (fn (m) (match m ((M xs) xs))))\n\
         (data (M a) (opaque) (generate-via internal.mk) (canonical-via un) (M a))",
    )
    .unwrap();
    let it = c.ls("m.M").unwrap().into_iter().next().unwrap();
    assert_eq!(
        it.type_text,
        "(m.M a) (opaque) (generate-via internal.mk) (canonical-via un)"
    );
}

#[test]
fn renames_that_break_a_via_name_are_refused() {
    let mut c = cb();
    let ds = c
        .rename(Kind::Term, "geo.shape-of", "geo.make-shape")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.via_rename", "{ds:?}");
    assert!(ds[0].hint.as_deref().unwrap().contains("generate-via"));
    let ds = c
        .rename(Kind::Data, "geo.Shape", "other.Shape")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.via_rename", "{ds:?}");
    assert!(ds[0].hint.as_deref().unwrap().contains("rename_namespace"));
    c.rename(Kind::Data, "geo.Shape", "geo.Figure").unwrap(); // same namespace: fine
    c.rename_namespace("geo", "shapes").unwrap(); // everything moves together
    assert!(
        c.view("shapes.Figure")
            .unwrap()
            .source
            .contains("(generate-via shape-of)")
    );
}

#[test]
fn a_namespace_rename_that_splits_a_type_from_its_via_function_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace v)\n(def internal.mk (fn (n) (V n)))\n(data T (opaque) (generate-via internal.mk) (V Int))",
    )
    .unwrap();
    let ds = c.rename_namespace("v.internal", "w").unwrap_err();
    assert_eq!(ds[0].code, "store.via_rename", "{ds:?}");
    assert!(ds[0].hint.is_some());
    c.rename_namespace("v", "u").unwrap();
}

#[test]
fn a_rename_that_moves_constructor_users_outside_is_refused() {
    let mut c = cb();
    c.define("(namespace geo.internal.deep)\n(def r (fn (s) (match s ((Circle x) x))))")
        .unwrap();
    let ds = c.rename_namespace("geo.internal.deep", "zzz").unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    assert!(ds[0].hint.is_some());
    c.rename_namespace("geo.internal.deep", "geo.internal.other")
        .unwrap();
    // `rename` of a definition to another namespace too.
    c.define("(namespace geo)\n(def unit-c (Circle 1))")
        .unwrap();
    let ds = c
        .rename(Kind::Term, "geo.unit-c", "other.unit-c")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    c.rename(Kind::Term, "geo.unit-c", "geo.internal.unit-c")
        .unwrap();
}

#[test]
fn propagation_applies_the_opaque_rule() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(namespace pl)\n(data P (Pt Int))").unwrap();
    c.define("(def other.mk (pl.Pt 1))").unwrap();
    c.define("(namespace pl)\n(def one (Pt 1))").unwrap();
    let up = c
        .update("pl.P", "(namespace pl)\n(data P (opaque) (Pt Int))")
        .unwrap();
    let t = up
        .todo
        .iter()
        .find(|t| t.name == "other.mk")
        .unwrap_or_else(|| panic!("{up:?}"));
    assert!(t.reason.starts_with("resolve.opaque_ctor"), "{}", t.reason);
    // Code in the type's namespace still moves.
    assert!(up.todo.iter().all(|t| t.name != "pl.one"), "{up:?}");
    assert!(c.todo().unwrap().iter().any(|t| t.name == "other.mk"));
}

fn plant(c: &mut Codebase, prop: MemberRef) {
    c.record_check(&CheckRecord {
        prop,
        implementation: None,
        status: "passed".into(),
        trials: 1,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: "sampled".into(),
        bound: None,
        complete: false,
        generator: 0,
    })
    .unwrap();
}

/// `cb()` with a law over `geo.Shape` whose check is planted, and an unrelated one.
fn with_checks() -> (Codebase, MemberRef, MemberRef) {
    let mut c = cb();
    c.define("(law geo.law-size (fn (s) (>= (geo.radius s) -1000000)))")
        .unwrap();
    c.define("(law plain (fn (n) (>= (* n n) 0)))").unwrap();
    let law = c
        .current_member(Kind::Law, "geo.law-size")
        .unwrap()
        .unwrap();
    let plain = c.current_member(Kind::Law, "plain").unwrap().unwrap();
    plant(&mut c, law);
    plant(&mut c, plain);
    (c, law, plain)
}

#[test]
fn a_moved_via_function_invalidates_checks_of_the_types_users() {
    let (mut c, law, plain) = with_checks();
    // The law does not call shape-of, so its hash does not move; the record must still go.
    c.update(
        "geo.shape-of",
        "(namespace geo)\n(def shape-of (fn (r) (Circle (+ r 1))))",
    )
    .unwrap();
    assert_eq!(
        c.current_member(Kind::Law, "geo.law-size").unwrap(),
        Some(law)
    );
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn a_canonical_name_move_invalidates_checks_of_the_types_users() {
    // A twin whose name ranks first becomes the type's canonical name, so its own via function
    // generates the type from now on.
    let (mut c, law, plain) = with_checks();
    c.define(
        "(namespace aa)\n(def shape-of (fn (r) (Circle (+ r 2))))\n\
         (data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    assert_eq!(
        c.current_member(Kind::Law, "geo.law-size").unwrap(),
        Some(law)
    );
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());

    // A namespace rename that ranks a twin first.
    let (mut c, law, plain) = with_checks();
    c.define(
        "(namespace zz)\n(def shape-of (fn (r) (Circle (+ r 2))))\n\
         (data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    assert!(
        c.check_record(law, None).unwrap().is_some(),
        "geo.Shape stays canonical"
    );
    c.rename_namespace("geo", "zzz").unwrap();
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn moves_that_keep_the_via_functions_keep_the_checks() {
    let (mut c, law, plain) = with_checks();
    c.rename_namespace("geo", "shapes").unwrap();
    assert!(c.check_record(law, None).unwrap().is_some());
    c.update(
        "shapes.radius",
        "(namespace shapes)\n(def radius (fn (s) (match s ((Circle r) (+ r 0)))))",
    )
    .unwrap();
    // The law moved (it calls radius); its new member has no record, and nothing else broke.
    assert!(
        c.current_member(Kind::Law, "shapes.law-size")
            .unwrap()
            .is_some()
    );
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn invalidation_follows_dependents_that_are_not_properties() {
    // unit-law mentions no Shape, but calls unit-r, which calls radius, which takes a Shape.
    let (mut c, _, plain) = with_checks();
    c.define("(def geo.small (geo.shape-of 1))\n(def geo.unit-r (geo.radius geo.small))")
        .unwrap();
    c.define("(law unit-law (fn (n) (>= (+ n geo.unit-r) n)))")
        .unwrap();
    let law = c.current_member(Kind::Law, "unit-law").unwrap().unwrap();
    plant(&mut c, law);
    // A twin that ranks first moves the canonical name without moving any of these hashes.
    c.define(
        "(namespace aa)\n(def shape-of (fn (r) (Circle (+ r 2))))\n\
         (data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    assert_eq!(c.current_member(Kind::Law, "unit-law").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn stale_adequacy_rows_are_dropped() {
    let (mut c, law, _) = with_checks();
    // `size`'s spec property takes a Shape, but `size` itself does not.
    c.define(
        "(def geo2.size (fn (n) (+ n 1)))\n\
         (spec geo2.size : (-> Int Int) (prop p (fn (s) (>= (geo2.size (geo.radius s)) -1000000))))",
    )
    .unwrap();
    c.define(
        "(def inc (fn (n) (+ n 2)))\n(spec inc : (-> Int Int) (prop q (fn (n) (> (inc n) n))))",
    )
    .unwrap();
    let size = c.current_member(Kind::Term, "geo2.size").unwrap().unwrap();
    let radius = c.current_member(Kind::Term, "geo.radius").unwrap().unwrap();
    let inc = c.current_member(Kind::Term, "inc").unwrap().unwrap();
    // A law's adequacy is keyed by the law alone.
    let law_key = alang_store::spec_key(&[law]);
    let spec_key = Hash::of(b"some spec");
    c.record_adequacy(spec_key, size, "cfg", 10, "{}").unwrap();
    c.record_adequacy(law_key, radius, "cfg", 10, "{}").unwrap();
    c.record_adequacy(spec_key, inc, "cfg", 10, "{}").unwrap();
    c.update(
        "geo.shape-of",
        "(namespace geo)\n(def shape-of (fn (r) (Circle (+ r 1))))",
    )
    .unwrap();
    assert_eq!(c.adequacy_record(spec_key, size, "cfg").unwrap(), None);
    assert_eq!(c.adequacy_record(law_key, radius, "cfg").unwrap(), None);
    assert!(c.adequacy_record(spec_key, inc, "cfg").unwrap().is_some());
}

#[test]
fn propagation_sends_a_whole_recursive_group_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(namespace pl)\n(data P (Pt Int))").unwrap();
    // Only `ev` uses the constructor; `od` is in its group.
    c.define(
        "(namespace other)\n(def ev (fn (n) (if (eq n 0) (pl.Pt 0) (od (- n 1)))))\n\
         (def od (fn (n) (ev n)))",
    )
    .unwrap();
    let up = c
        .update("pl.P", "(namespace pl)\n(data P (opaque) (Pt Int))")
        .unwrap();
    for n in ["other.ev", "other.od"] {
        let t = up
            .todo
            .iter()
            .find(|t| t.name == n)
            .unwrap_or_else(|| panic!("{n}: {up:?}"));
        assert!(
            t.reason.starts_with("resolve.opaque_ctor"),
            "{n}: {}",
            t.reason
        );
    }
}

/// A library `g` whose opaque `geo.Shape` its root code builds through `geo.mk`.
fn g_bundle() -> alang_store::Bundle {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(
        "(namespace g.geo)\n(data Shape (opaque) (Circle Int))\n(def mk (fn (r) (Circle r)))",
    )
    .unwrap();
    dev.define("(namespace g)\n(def one (geo.mk 1))").unwrap();
    dev.pack("g", None, Some("1")).unwrap()
}

fn set_source(b: &mut alang_store::Bundle, name: &str, source: &str) {
    let s = b.sources.iter_mut().find(|s| s.name == name).unwrap();
    s.source = source.to_string();
}

#[test]
fn a_bundles_own_opaque_constructors_follow_the_rule() {
    // Used inside the type's (relative) namespace, it installs.
    let b = g_bundle();
    Codebase::open_in_memory()
        .unwrap()
        .install(&b, None, "t")
        .unwrap();
    // Used outside it, the bundle is refused.
    let mut bad = g_bundle();
    set_source(&mut bad, "one", "(def one (geo.Circle 1))");
    let ds = Codebase::open_in_memory()
        .unwrap()
        .install_trusted(&bad, None, "t")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
    assert!(ds[0].message.contains("geo.Shape"), "{}", ds[0].message);
}

#[test]
fn a_bundle_cannot_use_a_dependencys_opaque_constructors() {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.install(&g_bundle(), Some("a.lib.g"), "t").unwrap();
    dev.define("(namespace a)\n(def top (lib.g.geo.mk 2))")
        .unwrap();
    let mut a = dev.pack("a", None, Some("1")).unwrap();
    Codebase::open_in_memory()
        .unwrap()
        .install(&a, None, "t")
        .unwrap();
    set_source(&mut a, "top", "(def top (lib.g.geo.Circle 2))");
    let ds = Codebase::open_in_memory()
        .unwrap()
        .install_trusted(&a, None, "t")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.opaque_ctor", "{ds:?}");
}

#[test]
fn unassuming_a_via_function_that_needs_it_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace geo)\n(def shape-of (fn (r) (if (> r 100) (shape-of (- r 1)) (Circle r))))\n\
         (assume-total shape-of)\n(data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    let ds = c.unassume("geo.shape-of").unwrap_err();
    assert_eq!(ds[0].code, "type.bad_generate_via", "{ds:?}");
    assert!(
        ds[0].hint.as_deref().unwrap().contains("assume-total"),
        "{ds:?}"
    );
    assert!(
        c.assumptions()
            .unwrap()
            .iter()
            .any(|a| a.name == "geo.shape-of")
    );
}

/// A8: `(f (g v))` must check, so g's result is f's argument at the same type arguments.
#[test]
fn a_canonical_via_whose_result_is_not_the_generate_via_argument_is_refused() {
    let mis = "(namespace b)
(data (L a) (N) (C a (L a)))
(def mis-of (fn (xs) (Mis xs)))
(def mis-n (fn (m) (match m ((Mis xs) 0))))
(data Mis (opaque) (generate-via mis-of) (canonical-via mis-n) (Mis (L Int)))";
    let mut c = Codebase::open_in_memory().unwrap();
    let ds = c.define(mis).unwrap_err();
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(ds[0].code, "type.bad_canonical_via", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("b.Mis/canonical-via"), "{ds:?}");
    assert!(
        ds[0]
            .message
            .contains("its result must be `b.mis-of`'s argument type (b.L Int); it is Int"),
        "{}",
        ds[0].message
    );
    // Lined up, it defines; an update of g alone that breaks the pairing is refused at g.
    c.define(&mis.replace("((Mis xs) 0)", "((Mis xs) xs)"))
        .unwrap();
    let ds = c
        .update(
            "b.mis-n",
            "(namespace b)\n(def mis-n (fn (m) (match m ((Mis xs) 0))))",
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.bad_canonical_via", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("b.mis-n"), "{ds:?}");
    // Nothing broken was stored, so other code defines as usual.
    c.define("(namespace c)\n(def f (fn (x) (+ x 1)))").unwrap();
}

/// Propagation that changes f's argument type sends f to todo with the pairing refusal.
#[test]
fn propagation_that_breaks_the_round_trip_pairing_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace b)
(data (L a) (N) (C a (L a)))
(def rep (fn (xs) xs))
(def mis-of (fn (xs) (Mis (rep xs))))
(def mis-n (fn (m) (match m ((Mis xs) xs))))
(data Mis (opaque) (generate-via mis-of) (canonical-via mis-n) (Mis (L Int)))",
    )
    .unwrap();
    let u = c
        .update("b.rep", "(namespace b)\n(def rep (fn (n) (C n (N))))")
        .unwrap();
    assert!(
        u.todo.iter().any(|t| t.name == "b.mis-of"
            && t.reason.starts_with("type.bad_canonical_via:")
            && t.reason.contains("argument type Int; it is (b.L Int)")),
        "{u:?}"
    );
}

/// A library `name` (version `version`) whose opaque `geo.Shape` is generated through
/// `geo.shape-of`, which adds `k`; without `with_type`, it holds only an unrelated term.
fn shape_lib(name: &str, k: i64, version: &str, with_type: bool) -> alang_store::Bundle {
    let mut dev = Codebase::open_in_memory().unwrap();
    let src = if with_type {
        format!(
            "(namespace {name}.geo)\n(def shape-of (fn (r) (Circle (+ r {k}))))\n\
             (def radius (fn (s) (match s ((Circle r) r))))\n\
             (data Shape (opaque) (generate-via shape-of) (Circle Int))"
        )
    } else {
        format!("(namespace {name})\n(def other {k})")
    };
    dev.define(&src).unwrap();
    dev.pack(name, None, Some(version)).unwrap()
}

/// An image with `shape_lib("b", 0)` at `lib.b`, a law over its `geo.Shape` and an unrelated
/// law, both with planted checks.
fn lib_with_checks() -> (Codebase, MemberRef, MemberRef) {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&shape_lib("b", 0, "1", true), None, "t").unwrap();
    c.define("(law law-size (fn (s) (>= (lib.b.geo.radius s) -1000000)))")
        .unwrap();
    c.define("(law plain (fn (n) (>= (* n n) 0)))").unwrap();
    let law = c.current_member(Kind::Law, "law-size").unwrap().unwrap();
    let plain = c.current_member(Kind::Law, "plain").unwrap().unwrap();
    plant(&mut c, law);
    plant(&mut c, plain);
    (c, law, plain)
}

#[test]
fn an_upgrade_that_moves_a_via_function_invalidates_checks_of_the_types_users() {
    // The type's hash and the law's stay; only shape-of's body changes.
    let (mut c, law, plain) = lib_with_checks();
    let shape = c.current_member(Kind::Data, "lib.b.geo.Shape").unwrap();
    let up = c
        .upgrade("lib.b", &shape_lib("b", 1, "2", true), "t", false)
        .unwrap();
    assert!(
        up.changed.iter().any(|ch| ch.name == "lib.b.geo.shape-of"),
        "{up:?}"
    );
    assert_eq!(
        c.current_member(Kind::Data, "lib.b.geo.Shape").unwrap(),
        shape
    );
    assert_eq!(c.current_member(Kind::Law, "law-size").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn an_upgrade_that_drops_a_twin_invalidates_checks_of_the_types_users() {
    // lib.a's twin ranks first, so its shape-of generates the type; when an upgrade drops it,
    // lib.b's becomes canonical again.
    let (mut c, law, plain) = lib_with_checks();
    c.install(&shape_lib("a", 2, "1", true), None, "t").unwrap();
    plant(&mut c, law);
    c.upgrade("lib.a", &shape_lib("a", 3, "2", false), "t", false)
        .unwrap();
    assert_eq!(c.current_member(Kind::Law, "law-size").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn installing_or_removing_a_twin_invalidates_checks_of_the_types_users() {
    let (mut c, law, plain) = lib_with_checks();
    // Installed, lib.a's twin ranks first: its shape-of generates the type from now on.
    c.install(&shape_lib("a", 2, "1", true), None, "t").unwrap();
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
    // Removed, lib.b's is canonical again: the law's check and adequacy rows go, an unrelated
    // law's stay.
    plant(&mut c, law);
    c.define("(def inc (fn (n) (+ n 1)))").unwrap();
    let inc = c.current_member(Kind::Term, "inc").unwrap().unwrap();
    let key = |m: MemberRef| alang_store::spec_key(&[m]);
    c.record_adequacy(key(law), inc, "cfg", 10, "{}").unwrap();
    c.record_adequacy(key(plain), inc, "cfg", 10, "{}").unwrap();
    c.remove_lib("lib.a", false).unwrap();
    assert_eq!(c.current_member(Kind::Law, "law-size").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
    assert_eq!(c.adequacy_record(key(law), inc, "cfg").unwrap(), None);
    assert!(c.adequacy_record(key(plain), inc, "cfg").unwrap().is_some());
}

#[test]
fn library_operations_that_keep_the_via_functions_keep_the_checks() {
    let (mut c, law, plain) = lib_with_checks();
    // A library with no twin, installed and removed.
    c.install(&shape_lib("z", 0, "1", false), None, "t")
        .unwrap();
    c.remove_lib("lib.z", false).unwrap();
    // A twin that ranks after lib.b, installed and removed.
    c.install(&shape_lib("zz", 5, "1", true), None, "t")
        .unwrap();
    c.remove_lib("lib.zz", false).unwrap();
    assert!(c.check_record(law, None).unwrap().is_some());
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn unmounting_a_twin_invalidates_checks_of_the_types_users() {
    // Both mounted, lib.a's twin ranks first. Unmounted, lib.b's names rank as a user's, so
    // lib.b.geo.Shape becomes canonical and its own shape-of generates the type.
    let (mut c, law, plain) = lib_with_checks();
    c.install(&shape_lib("a", 2, "1", true), None, "t").unwrap();
    plant(&mut c, law);
    c.unmount("lib.b").unwrap();
    assert_eq!(c.current_member(Kind::Law, "law-size").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn reinstalling_an_unnamed_type_with_a_moved_via_function_invalidates_checks() {
    // Removed with force, lib.b's Shape stays in the store unnamed (the law still uses it);
    // reinstalled with another shape-of, the same member is named again and generated
    // differently.
    let (mut c, law, plain) = lib_with_checks();
    c.remove_lib("lib.b", true).unwrap();
    // Removing it unbinds the via functions too, which drops the check; one made since stays.
    assert_eq!(c.check_record(law, None).unwrap(), None);
    plant(&mut c, law);
    c.install(&shape_lib("b", 1, "2", true), None, "t").unwrap();
    assert_eq!(c.current_member(Kind::Law, "law-size").unwrap(), Some(law));
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

#[test]
fn an_upgrade_that_keeps_the_via_functions_keeps_the_checks() {
    // Only an unrelated term changes, so the library's state does.
    let (mut c, law, plain) = lib_with_checks();
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(
        "(namespace b.geo)\n(def shape-of (fn (r) (Circle (+ r 0))))\n\
         (def radius (fn (s) (match s ((Circle r) r))))\n\
         (data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    dev.define("(namespace b)\n(def extra 1)").unwrap();
    let b = dev.pack("b", None, Some("2")).unwrap();
    let up = c.upgrade("lib.b", &b, "t", false).unwrap();
    assert!(up.added.iter().any(|(_, n)| n == "lib.b.extra"), "{up:?}");
    assert!(c.check_record(law, None).unwrap().is_some());
    assert!(c.check_record(plain, None).unwrap().is_some());
}

/// Renaming a definition onto a via name nothing binds gives the type that function, so the
/// checks of the type's users go (A1.4). No store operation unbinds a via name (renames and
/// namespace moves that would are refused), so the image is forged: `geo.shape-of` is renamed
/// behind the store's back.
#[test]
fn renaming_onto_an_unbound_via_name_invalidates_checks_of_the_types_users() {
    let path = std::env::temp_dir().join(format!("alang-opaque-unbound-{}.db", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let mut c = Codebase::open(&path).unwrap();
    c.define(GEO).unwrap();
    c.define("(law geo.law-size (fn (s) (>= (geo.radius s) -1000000)))")
        .unwrap();
    c.define("(law plain (fn (n) (>= (* n n) 0)))").unwrap();
    c.define("(namespace geo)\n(def other-of (fn (r) (Circle (+ r 1))))")
        .unwrap();
    let law = c
        .current_member(Kind::Law, "geo.law-size")
        .unwrap()
        .unwrap();
    let plain = c.current_member(Kind::Law, "plain").unwrap().unwrap();
    drop(c);
    let conn = rusqlite::Connection::open(&path).unwrap();
    let n = conn
        .execute(
            "UPDATE names SET name = 'geo.shape-of-gone' WHERE kind = 'term' AND name = 'geo.shape-of'",
            [],
        )
        .unwrap();
    assert_eq!(n, 1);
    drop(conn);
    let mut c = Codebase::open(&path).unwrap().snapshot().unwrap();
    for ext in ["", "-wal", "-shm", "-journal"] {
        let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
    }
    plant(&mut c, law);
    plant(&mut c, plain);
    c.rename(Kind::Term, "geo.other-of", "geo.shape-of")
        .unwrap();
    assert_eq!(c.check_record(law, None).unwrap(), None);
    assert!(c.check_record(plain, None).unwrap().is_some());
}

/// A data update is checked with its via functions as they move with it: the functions are
/// typed at the old type until propagation re-checks them (A1.4).
#[test]
fn a_type_with_via_options_can_be_updated() {
    let mut c = cb();
    let u = c
        .update(
            "geo.Shape",
            "(namespace geo)\n(data Shape (opaque) (generate-via shape-of) (Circle Int) (Sq Int))",
        )
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    // `radius` does not cover the new constructor; the via function moved.
    assert!(u.todo.iter().all(|t| t.name == "geo.radius"), "{u:?}");
    assert!(u.moved.iter().any(|m| m.name == "geo.shape-of"), "{u:?}");
    let env = c.env().unwrap();
    let d = env.data("geo.Shape").unwrap();
    assert_eq!(d.ctors.len(), 2);
    let via = d.via_ctor.as_ref().expect("a pseudo-constructor");
    assert_eq!(via.name, "geo.shape-of");
    assert!(alang_types::generatable(&env, &[alang_types::Ty::con("geo.Shape")]).is_ok());
}

#[test]
fn an_update_may_add_a_via_option() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data U (U Int))\n(def u-n (fn (u) (match u ((U n) n))))")
        .unwrap();
    let u = c
        .update("U", "(data U (canonical-via u-n) (U Int))")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert!(u.todo.is_empty(), "{u:?}");
    let env = c.env().unwrap();
    assert_eq!(env.data("U").unwrap().canonical_via.as_deref(), Some("u-n"));
    assert!(c.view("U").unwrap().source.contains("(canonical-via u-n)"));
}

/// The image as far as these tests look: each name's member, and the todo list.
type Snapshot = (Vec<Option<MemberRef>>, Vec<(Kind, String)>);

fn snapshot_of(c: &Codebase, names: &[(Kind, &str)]) -> Snapshot {
    (
        names
            .iter()
            .map(|(k, n)| c.current_member(*k, n).unwrap())
            .collect(),
        c.todo()
            .unwrap()
            .into_iter()
            .map(|t| (t.kind, t.name))
            .collect(),
    )
}

#[test]
fn an_update_whose_via_function_no_longer_fits_is_refused() {
    // The moved function's view now holds a function.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def cb-v (fn (c) (match c ((Cb n) n))))\n(data Cb (canonical-via cb-v) (Cb Int))")
        .unwrap();
    // A law about Cb, checked, and a name already in todo: both stay as they were.
    c.define("(law cb-law (fn (c) (>= (* (cb-v c) (cb-v c)) 0)))")
        .unwrap();
    let law = c.current_member(Kind::Law, "cb-law").unwrap().unwrap();
    plant(&mut c, law);
    c.define("(def k (fn (n) (+ n 1)))\n(def uses-k (fn (n) (k n)))")
        .unwrap();
    c.update("k", "(def k (fn (n) (Pair n n)))").unwrap();
    let names = [
        (Kind::Data, "Cb"),
        (Kind::Term, "cb-v"),
        (Kind::Law, "cb-law"),
    ];
    let before = snapshot_of(&c, &names);
    assert_eq!(before.1, [(Kind::Term, "uses-k".to_string())]);
    let ds = c
        .update("Cb", "(data Cb (canonical-via cb-v) (Cb (-> Int Int)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "type.bad_canonical_via", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("Cb/canonical-via"), "{ds:?}");
    assert!(ds[0].message.contains("hold a function"), "{ds:?}");
    assert_eq!(snapshot_of(&c, &names), before);
    assert!(c.check_record(law, None).unwrap().is_some());
    // The function cannot move at all: it no longer type-checks against the new type.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(namespace geo)\n(def shape-of (fn (r) (Circle (+ r 0))))\n\
         (data Shape (opaque) (generate-via shape-of) (Circle Int))",
    )
    .unwrap();
    let names = [(Kind::Data, "geo.Shape"), (Kind::Term, "geo.shape-of")];
    let before = snapshot_of(&c, &names);
    let ds = c
        .update(
            "geo.Shape",
            "(namespace geo)\n(data Shape (opaque) (generate-via shape-of) (Circle Bool))",
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.bad_generate_via", "{ds:?}");
    assert_eq!(
        ds[0].path.as_deref(),
        Some("geo.Shape/generate-via"),
        "{ds:?}"
    );
    assert!(
        ds[0]
            .message
            .contains("`geo.shape-of` is `geo.Shape`'s generate-via, and it does not check against the updated `geo.Shape`: type.mismatch"),
        "{ds:?}"
    );
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(hint.contains("update `geo.shape-of`"), "{hint}");
    assert_eq!(snapshot_of(&c, &names), before);
}

/// T's view already returns a U; a data update that gives U a view returning T would close the
/// cycle. T did not move, so its view `t-u` goes to todo like any dependent: T still names the
/// old `t-u`, whose view is the old U, which has no view of its own.
#[test]
fn a_data_update_that_would_close_a_canonical_cycle_sends_the_view_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def t-u (fn (t) (match t ((T n) (U n)))))
(data T (canonical-via t-u) (T Int))
(data U (U Int))
(def u-t (fn (u) (match u ((U n) (T n)))))",
    )
    .unwrap();
    let t_u = c.current_member(Kind::Term, "t-u").unwrap();
    let u = c
        .update("U", "(data U (canonical-via u-t) (U Int))")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    let t = u
        .todo
        .iter()
        .find(|t| t.name == "t-u")
        .unwrap_or_else(|| panic!("{u:?}"));
    assert!(
        t.reason.starts_with("type.bad_canonical_via:"),
        "{}",
        t.reason
    );
    assert!(
        t.reason
            .contains("`T`'s canonical view reaches `T` again through `U`'s canonical-via"),
        "{}",
        t.reason
    );
    assert_eq!(c.current_member(Kind::Term, "t-u").unwrap(), t_u);
    assert!(c.view("U").unwrap().source.contains("(canonical-via u-t)"));
}

/// A type with via options that moves because a type it holds was updated keeps them: its via
/// functions move after it (A1.4).
#[test]
fn a_type_moved_by_propagation_keeps_its_via_options() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(data T (T Int))
(def v-n (fn (v) (match v ((V t) t))))
(data V (canonical-via v-n) (V T))",
    )
    .unwrap();
    let v = c.current_member(Kind::Data, "V").unwrap();
    let u = c
        .update("T", "(data T (T Int) (T2 Bool))")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert!(u.todo.is_empty(), "{u:?}");
    assert!(u.moved.iter().any(|m| m.name == "V"), "{u:?}");
    assert!(u.moved.iter().any(|m| m.name == "v-n"), "{u:?}");
    assert_ne!(c.current_member(Kind::Data, "V").unwrap(), v);
    let env = c.env().unwrap();
    assert_eq!(env.data("V").unwrap().canonical_via.as_deref(), Some("v-n"));
}

/// A via function of a type the update did not move, which cannot follow the types that did,
/// goes to todo like any other dependent: its type still names the old, valid version.
#[test]
fn a_via_function_of_an_unmoved_type_that_cannot_follow_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(data T (T Int))
(def v-t (fn (v) (match v ((V n) (T n)))))
(data V (canonical-via v-t) (V Int))",
    )
    .unwrap();
    let (v, v_t) = (
        c.current_member(Kind::Data, "V").unwrap(),
        c.current_member(Kind::Term, "v-t").unwrap(),
    );
    let u = c
        .update("T", "(data T (T Bool))")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    let names: Vec<(Kind, &str)> = u.todo.iter().map(|t| (t.kind, t.name.as_str())).collect();
    assert_eq!(names, [(Kind::Term, "v-t")], "{u:?}");
    assert_eq!(c.current_member(Kind::Data, "V").unwrap(), v);
    assert_eq!(c.current_member(Kind::Term, "v-t").unwrap(), v_t);
}

/// A library upgrade that moves one of its data types and changes a function a user's via
/// function calls is not refused over the user's function, which goes to todo.
#[test]
fn an_upgrade_is_not_refused_over_an_unmoved_users_via_function() {
    let lib = |v2: bool| {
        let mut dev = Codebase::open_in_memory().unwrap();
        let src = if v2 {
            "(namespace w)\n(def size (fn (n) (Pair n n)))\n(data Box (Box Int) (Box2 Int))"
        } else {
            "(namespace w)\n(def size (fn (n) n))\n(data Box (Box Int))"
        };
        dev.define(src).unwrap();
        dev.pack("w", None, Some(if v2 { "2" } else { "1" }))
            .unwrap()
    };
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&lib(false), None, "t").unwrap();
    c.define(
        "(def v-n (fn (v) (match v ((V n) (lib.w.size n)))))\n(data V (canonical-via v-n) (V Int))",
    )
    .unwrap();
    let up = c
        .upgrade("lib.w", &lib(true), "t", false)
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert!(up.changed.iter().any(|ch| ch.name == "lib.w.Box"), "{up:?}");
    assert!(up.todo.iter().any(|t| t.name == "v-n"), "{up:?}");
    assert_eq!(
        c.env().unwrap().data("V").unwrap().canonical_via.as_deref(),
        Some("v-n")
    );
}

/// An option an update adds that names a missing function, or one outside the type's
/// namespace, is fixed as the option's own hint says: there is no old function to carry over.
#[test]
fn an_added_option_keeps_its_own_hint() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(namespace geo)\n(data U (U Int))").unwrap();
    // A root type's option names its function in full, so it can name one outside its home.
    c.define("(data R (R Int))").unwrap();
    c.define("(def other.g (fn (u) (match u ((R n) n))))")
        .unwrap();
    for (src, why, hint) in [
        (
            "(namespace geo)\n(data U (canonical-via nope) (U Int))",
            "no definition is named",
            "define `geo.nope` in `geo`",
        ),
        (
            "(data R (canonical-via other.g) (R Int))",
            "outside",
            "move `other.g` to the root namespace",
        ),
    ] {
        let target = if src.starts_with("(namespace") {
            "geo.U"
        } else {
            "R"
        };
        let ds = c.update(target, src).unwrap_err();
        assert_eq!(ds[0].code, "type.bad_canonical_via", "{src}: {ds:?}");
        assert!(ds[0].message.contains(why), "{src}: {ds:?}");
        let h = ds[0].hint.as_deref().unwrap();
        assert!(h.starts_with(hint), "{src}: {h}");
        assert!(!h.contains("together"), "{src}: {h}");
    }
}
