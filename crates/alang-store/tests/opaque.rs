//! Opaque types (L1): the constructor scope rule (A9).

use alang_store::Codebase;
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
