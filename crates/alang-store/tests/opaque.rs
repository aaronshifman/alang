//! Opaque types (L1): the constructor scope rule (A9), and the data options' store side (A1):
//! `ls`, renames, and dropping check results a via function's move made stale.

use alang_store::{CheckRecord, Codebase, Kind, MemberRef};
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
        "use `geo.Shape`'s functions instead, such as `geo.shape-of`, `geo.grow`, `geo.small`"
    );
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
    let (mut c, law, _) = with_checks();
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
}
