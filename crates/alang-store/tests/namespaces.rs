#![allow(clippy::result_large_err)]

use alang_store::*;

fn cb() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

#[test]
fn a_types_namespace_is_not_part_of_its_hash() {
    let mut a = cb();
    let mut b = cb();
    let da = a
        .define("(data geo.Shape (geo.Circle Float) (geo.Square Float))")
        .unwrap();
    let db = b
        .define("(data Shape (Circle Float) (Square Float))")
        .unwrap();
    assert_eq!(da.items[0].hash, db.items[0].hash);
    let env = a.env().unwrap();
    assert!(env.ctors.contains_key("geo.Circle"));
    assert!(!env.ctors.contains_key("Circle"));
    // An empty type is tagged with its last segment only.
    let ea = a.define("(data geo.Void)").unwrap();
    let eb = b.define("(data Void)").unwrap();
    assert_eq!(ea.items[0].hash, eb.items[0].hash);
}

fn code<T: std::fmt::Debug>(r: Result<T, Vec<alang_syntax::Diagnostic>>) -> String {
    r.unwrap_err()[0].code.clone()
}

const GEO: &str = "(namespace geo)\n(data Shape (Circle Float) (Rect Float Float))\n\
    (def area (fn (s) (match s ((Circle r) (*. 3.0 (*. r r))) ((Rect w h) (*. w h)))))";

#[test]
fn a_namespace_directive_qualifies_what_a_batch_defines() {
    let mut c = cb();
    let d = c.define(GEO).unwrap();
    let got: Vec<(&str, &str)> = d
        .items
        .iter()
        .map(|i| (i.name.as_str(), i.type_text.as_str()))
        .collect();
    assert_eq!(
        got,
        vec![
            ("geo.Shape", "geo.Shape"),
            ("geo.area", "(-> geo.Shape Float)")
        ]
    );
    assert!(c.env().unwrap().ctors.contains_key("geo.Circle"));
}

#[test]
fn directives_do_not_change_hashes() {
    let mut a = cb();
    let mut b = cb();
    let da = a.define(GEO).unwrap();
    let db = b
        .define(
            "(data geo.Shape (Circle Float) (Rect Float Float))\n\
             (def geo.area (fn (s) (match s ((geo.Circle r) (*. 3.0 (*. r r))) ((geo.Rect w h) (*. w h)))))",
        )
        .unwrap();
    let hashes = |d: &Defined| d.items.iter().map(|i| i.hash).collect::<Vec<_>>();
    assert_eq!(hashes(&da), hashes(&db));
}

#[test]
fn bare_names_resolve_by_namespace_use_and_suffix() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define("(namespace text)\n(def area (fn (s) (string-length s)))")
        .unwrap();
    // `Circle` is a unique suffix.
    c.define("(def unit-area (geo.area (Circle 1.0)))").unwrap();
    // There are two `area`s, so a bare one is ambiguous ...
    assert_eq!(
        code(c.define("(def a (area (Circle 1.0)))")),
        "resolve.ambiguous"
    );
    // ... unless a `use` or the batch's namespace picks one.
    c.define("(use text)\n(def b (area \"four\"))").unwrap();
    c.define("(namespace geo)\n(def c (area (Rect 1.0 2.0)))")
        .unwrap();
    assert_eq!(
        code(c.define("(use nowhere)\n(def d 1)")),
        "resolve.unknown_namespace"
    );
    // Unknown names keep the checker's codes.
    assert_eq!(code(c.define("(def e (nope 1))")), "resolve.unknown_var");
}

#[test]
fn internal_names_stay_inside_their_namespace() {
    let mut c = cb();
    c.define("(namespace m)\n(def internal.secret 41)\n(def answer (+ internal.secret 1))")
        .unwrap();
    assert_eq!(
        code(c.define("(def peek m.internal.secret)")),
        "resolve.private"
    );
    c.define("(namespace m.sub)\n(def also m.internal.secret)")
        .unwrap();
}

#[test]
fn locals_shadow_namespaced_names() {
    let mut c = cb();
    c.define("(namespace a)\n(def x 1)\n(def id (fn (x) x))")
        .unwrap();
    assert_eq!(
        c.view("a.id").unwrap().item.type_text,
        "(forall (a) (-> a a))"
    );
}

#[test]
fn update_resolves_in_the_names_namespace() {
    let mut c = cb();
    c.define(GEO).unwrap();
    // The form may name the target relative to its namespace ...
    c.update(
        "geo.area",
        "(def area (fn (s) (match s ((Circle r) (*. r r)) ((Rect w h) (*. w h)))))",
    )
    .unwrap();
    // ... or in full.
    c.update(
        "geo.area",
        "(def geo.area (fn (s) (match s ((Circle r) r) ((Rect w h) w))))",
    )
    .unwrap();
    assert_eq!(
        code(c.update("geo.area", "(namespace other)\n(def area (fn (s) 1.0))")),
        "resolve.namespace_mismatch"
    );
    assert_eq!(
        code(c.update("geo.area", "(def perimeter (fn (s) 1.0))")),
        "store.update_mismatch"
    );
    assert_eq!(
        code(c.update("geo.area", "(def area 1.0)\n(def area2 2.0)")),
        "store.update_one_form"
    );
}

const DOUBLE: &str = "(namespace geo)\n(def double (fn (x) (* 2 x)))\n\
    (spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))";

#[test]
fn a_spec_on_a_namespaced_definition_is_named_in_full() {
    let mut c = cb();
    let d = c.define(DOUBLE).unwrap();
    let names: Vec<(Kind, &str)> = d.items.iter().map(|i| (i.kind, i.name.as_str())).collect();
    assert_eq!(
        names,
        vec![(Kind::Term, "geo.double"), (Kind::Spec, "geo.double/even")]
    );
    let props = c.props().unwrap();
    assert_eq!(props.len(), 1);
    assert_eq!(props[0].name, "geo.double/even");
    assert_eq!(props[0].target.as_deref(), Some("geo.double"));
    // The spec is updated through its target's full name, relative ...
    c.update(
        "geo.double",
        "(spec double : (-> Int Int) (prop odd-plus-one (fn (n) (eq (% (+ (double n) 1) 2) 1))))",
    )
    .unwrap();
    let props = c.props().unwrap();
    assert_eq!(props.len(), 1);
    assert_eq!(props[0].name, "geo.double/odd-plus-one");
    // ... or in full.
    c.update(
        "geo.double",
        "(spec geo.double : (-> Int Int) (prop even (fn (n) (eq (% (geo.double n) 2) 0))))",
    )
    .unwrap();
    let props = c.props().unwrap();
    assert_eq!(props[0].name, "geo.double/even");
    // The spec is shown under its target's namespace (amendment A6).
    assert_eq!(
        c.spec_source("geo.double").unwrap().unwrap(),
        "(namespace geo)\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))"
    );
    assert_eq!(
        c.view("geo.double/even").unwrap().source,
        "(namespace geo)\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))"
    );
}

#[test]
fn a_constructor_must_be_in_its_types_namespace() {
    let mut c = cb();
    assert_eq!(
        code(c.define("(data geo.Shape (other.Circle Float))")),
        "resolve.ctor_namespace"
    );
    c.define("(data geo.Shape (Circle Float))").unwrap();
    assert_eq!(
        code(c.update("geo.Shape", "(data geo.Shape (other.Circle Float))")),
        "resolve.ctor_namespace"
    );
}

#[test]
fn a_law_in_a_namespace() {
    let mut c = cb();
    let d = c.define("(namespace geo)\n(law l (eq 1 1))").unwrap();
    assert_eq!(
        (d.items[0].kind, d.items[0].name.as_str()),
        (Kind::Law, "geo.l")
    );
    let props = c.props().unwrap();
    assert_eq!(
        props
            .iter()
            .map(|p| (p.kind, p.name.as_str()))
            .collect::<Vec<_>>(),
        vec![(Kind::Law, "geo.l")]
    );
    c.update("geo.l", "(law l (eq 2 2))").unwrap();
}

#[test]
fn define_batches_resolves_sources_against_each_other() {
    let mut c = cb();
    let d = c
        .define_batches(&[
            "(namespace a)\n(use b)\n(def f (fn (x) (g x)))",
            "(namespace b)\n(def g (fn (x) (+ x 1)))\n(def h (a.f 2))",
        ])
        .unwrap();
    let mut names: Vec<&str> = d.items.iter().map(|i| i.name.as_str()).collect();
    names.sort();
    assert_eq!(names, vec!["a.f", "b.g", "b.h"]);
    assert_eq!(c.view("b.h").unwrap().item.type_text, "Int");
}

fn dependency_names(c: &Codebase, name: &str) -> Vec<String> {
    let mut out: Vec<String> = c
        .dependencies(name)
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    out.sort();
    out
}

#[test]
fn an_update_naming_its_target_in_full_still_resolves_in_its_namespace() {
    let mut c = cb();
    c.define("(def helper 1)").unwrap();
    c.define("(namespace geo)\n(def helper 2)\n(def k helper)")
        .unwrap();
    c.update("geo.k", "(def geo.k (+ helper 0))").unwrap();
    assert_eq!(dependency_names(&c, "geo.k"), vec!["geo.helper"]);
    assert!(c.view("geo.k").unwrap().source.contains("helper"));
    // A matching directive is fine.
    c.update("geo.k", "(namespace geo)\n(def k (+ helper 1))")
        .unwrap();
    assert_eq!(dependency_names(&c, "geo.k"), vec!["geo.helper"]);
    // With a directive, the binder is relative: this one is `geo.geo.k`.
    assert_eq!(
        code(c.update("geo.k", "(namespace geo)\n(def geo.k 1)")),
        "store.update_mismatch"
    );
    // A `use` in an update.
    c.define("(namespace other)\n(def thing 5)").unwrap();
    c.update("geo.k", "(use other)\n(def k thing)").unwrap();
    assert_eq!(dependency_names(&c, "geo.k"), vec!["other.thing"]);
    // A root name can't be updated under a namespace.
    assert_eq!(
        code(c.update("helper", "(namespace geo)\n(def helper 3)")),
        "resolve.namespace_mismatch"
    );
}

#[test]
fn an_update_moves_dependents_in_other_namespaces() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define("(def total (geo.area (geo.Circle 1.0)))").unwrap();
    let u = c
        .update(
            "geo.area",
            "(def area (fn (s) (match s ((Circle r) (*. r r)) ((Rect w h) (*. w h)))))",
        )
        .unwrap();
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    let moved: Vec<&str> = u.moved.iter().map(|m| m.name.as_str()).collect();
    assert!(moved.contains(&"total"), "{moved:?}");
}

#[test]
fn renaming_a_namespaced_term_rewrites_root_dependents() {
    let mut c = cb();
    c.define("(namespace geo)\n(def double (fn (x) (* 2 x)))")
        .unwrap();
    c.define("(def quad (fn (x) (geo.double (geo.double x))))")
        .unwrap();
    c.rename(Kind::Term, "geo.double", "geo.twice").unwrap();
    // `view` shows the rewritten reference by its shortest unambiguous suffix.
    assert_eq!(
        c.view("quad").unwrap().source,
        "(def quad (fn (x) (twice (twice x))))"
    );
    assert_eq!(dependency_names(&c, "quad"), vec!["geo.twice"]);
}

#[test]
fn binder_errors_are_rooted_at_the_full_name() {
    let mut c = cb();
    let ds = c
        .define_batches(&["(namespace x)(data T (z.A))", "(namespace y)(data T (z.A))"])
        .unwrap_err();
    let got: Vec<(&str, Option<&str>)> = ds
        .iter()
        .map(|d| (d.code.as_str(), d.path.as_deref()))
        .collect();
    assert_eq!(
        got,
        vec![
            ("resolve.ctor_namespace", Some("x.T")),
            ("resolve.ctor_namespace", Some("y.T"))
        ]
    );
}

#[test]
fn view_and_sources_print_short_names_under_a_header() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define("(namespace text)\n(def area (fn (s) (string-length s)))")
        .unwrap();
    c.define("(def b (text.area \"four\"))").unwrap();
    c.define(DOUBLE).unwrap();
    c.define("(namespace geo)\n(law doubles-one (eq (double 1) 2))")
        .unwrap();
    assert_eq!(
        c.view("geo.area").unwrap().source,
        "(namespace geo)\n(def area\n  (fn (s) (match s ((Circle r) (*. 3.0 (*. r r))) ((Rect w h) (*. w h)))))"
    );
    assert_eq!(
        c.view("geo.Shape").unwrap().source,
        "(namespace geo)\n(data Shape (Circle Float) (Rect Float Float))"
    );
    // A bare `area` would be ambiguous here, so `b` shows more of it.
    assert_eq!(c.view("b").unwrap().source, "(def b (text.area \"four\"))");
    // Specs (by row, and whole through `spec_source`) and laws print under the header too.
    let spec = "(namespace geo)\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))";
    assert_eq!(c.view("geo.double/even").unwrap().source, spec);
    assert_eq!(c.spec_source("geo.double").unwrap().unwrap(), spec);
    assert_eq!(
        c.view("geo.doubles-one").unwrap().source,
        "(namespace geo)\n(law doubles-one (eq (double 1) 2))"
    );
    let s = c.sources().unwrap();
    let shape = s.iter().find(|s| s.name == "geo.Shape").unwrap();
    assert_eq!(
        shape.source,
        "(namespace geo)\n(data Shape (Circle Float) (Rect Float Float))"
    );
    let found = |kind: Kind, name: &str| {
        s.iter()
            .find(|s| s.kind == kind && s.name == name)
            .unwrap()
            .source
            .clone()
    };
    assert_eq!(found(Kind::Spec, "geo.double"), spec);
    assert_eq!(
        found(Kind::Law, "geo.doubles-one"),
        "(namespace geo)\n(law doubles-one (eq (double 1) 2))"
    );
    // What `view` prints defines the same thing again.
    let mut d = cb();
    let texts: Vec<&str> = s.iter().map(|s| s.source.as_str()).collect();
    d.define_batches(&texts).unwrap();
    let snap = |c: &Codebase| {
        c.ls("")
            .unwrap()
            .into_iter()
            .map(|i| (i.kind, i.name, i.hash))
            .collect::<Vec<_>>()
    };
    assert_eq!(snap(&c), snap(&d));
    assert!(
        snap(&d)
            .iter()
            .any(|(k, n, _)| *k == Kind::Spec && n == "geo.double/even")
    );
    assert!(
        snap(&d)
            .iter()
            .any(|(k, n, _)| *k == Kind::Law && n == "geo.doubles-one")
    );
}

#[test]
fn a_form_that_cannot_be_written_under_its_header_prints_at_the_root() {
    let mut c = cb();
    c.define("(def step (fn (x) (+ x 1)))").unwrap();
    c.define("(namespace app)\n(def step (fn (x) (* x 2)))")
        .unwrap();
    // Under `(namespace app)`, `step` is `app.step`; nothing spells the root `step` there.
    c.define("(def app.f (fn (x) (step x)))").unwrap();
    c.define("(spec app.f : (-> Int Int) (prop p (fn (n) (eq (app.f n) (step n)))))")
        .unwrap();
    assert_eq!(
        c.view("app.f").unwrap().source,
        "(def app.f (fn (x) (step x)))"
    );
    let spec = c.spec_source("app.f").unwrap().unwrap();
    assert!(spec.starts_with("(spec app.f :"), "{spec}");
    assert_eq!(
        c.view("app.f").unwrap().spec.as_deref(),
        Some(spec.as_str())
    );
    let s = c.sources().unwrap();
    let f = s.iter().find(|s| s.name == "app.f").unwrap();
    assert_eq!(f.source, "(def app.f (fn (x) (step x)))");
    let mut d = cb();
    let texts: Vec<&str> = s.iter().map(|s| s.source.as_str()).collect();
    d.define_batches(&texts).unwrap();
    let snap = |c: &Codebase| {
        c.ls("")
            .unwrap()
            .into_iter()
            .map(|i| (i.kind, i.name, i.hash))
            .collect::<Vec<_>>()
    };
    assert_eq!(snap(&c), snap(&d));
}

#[test]
fn aliases_across_namespaces_each_show_their_own_source() {
    let mut c = cb();
    let a = c.define("(def one 1)").unwrap();
    let b = c.define("(namespace geo)\n(def one 1)").unwrap();
    assert_eq!(a.items[0].hash, b.items[0].hash);
    assert_eq!(c.view("one").unwrap().source, "(def one 1)");
    assert_eq!(
        c.view("geo.one").unwrap().source,
        "(namespace geo)\n(def one 1)"
    );
}

#[test]
fn an_unnamed_namespaced_member_keeps_its_member_source() {
    let mut c = cb();
    let d = c
        .define("(namespace geo)\n(def double (fn (x) (* 2 x)))")
        .unwrap();
    let old = d.items[0].hash;
    c.update("geo.double", "(def double (fn (x) (+ x x)))")
        .unwrap();
    let v = c.view(&format!("geo.double#{old}")).unwrap();
    assert!(v.item.name.starts_with("geo.double#"), "{}", v.item.name);
    assert_eq!(v.source, "(def geo.double (fn (x) (* 2 x)))");
    assert_eq!(v.spec, None);
}

#[test]
fn exporting_many_names_is_fast() {
    let mut c = cb();
    let src: String = (0..2000).map(|i| format!("(def n{i} {i})\n")).collect();
    c.define(&format!("(namespace big)\n{src}")).unwrap();
    let start = std::time::Instant::now();
    let s = c.sources().unwrap();
    assert_eq!(s.len(), 2000);
    assert!(start.elapsed().as_secs() < 5, "{:?}", start.elapsed());
}

#[test]
fn a_data_type_cannot_change_namespace_alone() {
    let mut c = cb();
    c.define(GEO).unwrap();
    let ds = c
        .rename(Kind::Data, "geo.Shape", "shapes.Shape")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.rename_namespace");
    // Within its namespace it can.
    c.rename(Kind::Data, "geo.Shape", "geo.Figure").unwrap();
    // Its constructors keep their names, so `geo.area` still matches on them.
    assert!(c.view("geo.area").unwrap().source.contains("(Circle r)"));
    assert_eq!(
        c.view("geo.area").unwrap().item.type_text,
        "(-> geo.Figure Float)"
    );
}

#[test]
fn rename_namespace_moves_everything_under_it() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define("(def total (geo.area (geo.Circle 1.0)))").unwrap();
    let before: Vec<_> = c.ls("").unwrap().into_iter().map(|i| i.hash).collect();
    let moved = c.rename_namespace("geo", "shapes").unwrap();
    assert_eq!(
        moved,
        vec![
            (
                Kind::Data,
                "geo.Shape".to_string(),
                "shapes.Shape".to_string()
            ),
            (
                Kind::Term,
                "geo.area".to_string(),
                "shapes.area".to_string()
            ),
        ]
    );
    let names: Vec<String> = c.ls("").unwrap().into_iter().map(|i| i.name).collect();
    assert_eq!(names, vec!["shapes.Shape", "shapes.area", "total"]);
    // Hashes don't change.
    let mut after: Vec<_> = c.ls("").unwrap().into_iter().map(|i| i.hash).collect();
    let mut before = before;
    before.sort();
    after.sort();
    assert_eq!(before, after);
    // Dependents' sources follow, and later re-checks still resolve.
    assert_eq!(
        c.view("total").unwrap().source,
        "(def total (area (Circle 1.0)))"
    );
    assert!(c.env().unwrap().ctors.contains_key("shapes.Circle"));
    c.update("shapes.area", "(def area (fn (s) 1.0))").unwrap();
    assert!(c.todo().unwrap().is_empty());
    let code = |r: Result<Vec<(Kind, String, String)>, Vec<alang_syntax::Diagnostic>>| {
        r.unwrap_err()[0].code.clone()
    };
    assert_eq!(code(c.rename_namespace("nowhere", "x")), "store.not_found");
    c.define("(def other.area 1)").unwrap();
    assert_eq!(
        code(c.rename_namespace("shapes", "other")),
        "store.name_exists"
    );
}

#[test]
fn rename_namespace_moves_specs_and_laws() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define(
        "(namespace geo)\n(spec area : (-> Shape Float) (prop pos (fn (r) (>=. (area (Circle r)) 0.0))))\n\
         (law l (eq (area (Rect 1.0 2.0)) 2.0))",
    )
    .unwrap();
    let moved = c.rename_namespace("geo", "shapes").unwrap();
    assert_eq!(
        moved,
        vec![
            (
                Kind::Data,
                "geo.Shape".to_string(),
                "shapes.Shape".to_string()
            ),
            (
                Kind::Term,
                "geo.area".to_string(),
                "shapes.area".to_string()
            ),
            (
                Kind::Spec,
                "geo.area/pos".to_string(),
                "shapes.area/pos".to_string()
            ),
            (Kind::Law, "geo.l".to_string(), "shapes.l".to_string()),
        ]
    );
    let props = c.props().unwrap();
    assert_eq!(
        props
            .iter()
            .map(|p| (p.kind, p.name.as_str()))
            .collect::<Vec<_>>(),
        vec![(Kind::Spec, "shapes.area/pos"), (Kind::Law, "shapes.l")]
    );
    // The spec still finds its implementation under the new name.
    let spec = props.iter().find(|p| p.kind == Kind::Spec).unwrap();
    assert!(matches!(
        c.implementation(spec).unwrap(),
        Implementation::Term(_)
    ));
    assert_eq!(
        c.view("shapes.area/pos").unwrap().source,
        "(namespace shapes)\n(spec area : (-> Shape Float) (prop pos (fn (r) (>=. (area (Circle r)) 0.0))))"
    );
    assert_eq!(
        c.view("shapes.l").unwrap().source,
        "(namespace shapes)\n(law l (eq (area (Rect 1.0 2.0)) 2.0))"
    );
    // Later updates of the moved spec and law resolve in the new namespace.
    c.update("shapes.l", "(law l (eq (area (Rect 2.0 2.0)) 4.0))")
        .unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn rename_namespace_carries_notes_and_todo() {
    let mut c = cb();
    c.define("(namespace geo)\n(def one 1)\n(def two (+ one 1))")
        .unwrap();
    c.note_add("geo.two", "two is one more than one").unwrap();
    c.update("geo.one", "(def one \"s\")").unwrap();
    assert_eq!(c.todo().unwrap()[0].name, "geo.two");
    c.rename_namespace("geo", "nums").unwrap();
    let todo = c.todo().unwrap();
    assert_eq!(
        todo.iter().map(|t| t.name.as_str()).collect::<Vec<_>>(),
        vec!["nums.two"]
    );
    assert_eq!(
        c.notes("nums.two").unwrap()[0].text,
        "two is one more than one"
    );
    c.update("nums.two", "(def two (string-append one \"!\"))")
        .unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn rename_namespace_refuses_nested_namespaces() {
    let mut c = cb();
    c.define(GEO).unwrap();
    assert_eq!(
        code(c.rename_namespace("geo", "geo.inner")),
        "store.invalid_name"
    );
    assert_eq!(code(c.rename_namespace("geo", "geo")), "store.invalid_name");
}

#[test]
fn renaming_a_term_across_namespaces_moves_its_spec() {
    let mut c = cb();
    c.define(DOUBLE).unwrap();
    c.rename(Kind::Term, "geo.double", "util.double").unwrap();
    let props = c.props().unwrap();
    assert_eq!(props[0].name, "util.double/even");
    assert!(matches!(
        c.implementation(&props[0]).unwrap(),
        Implementation::Term(_)
    ));
    assert_eq!(
        c.view("util.double/even").unwrap().source,
        "(namespace util)\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))"
    );
}

#[test]
fn rename_namespace_refuses_to_merge_specs() {
    let mut c = cb();
    c.define("(spec geo.f : (-> Int Int) (prop p (fn (n) (eq (geo.f n) n))))")
        .unwrap();
    c.define(
        "(def shapes.f (fn (x) \"s\"))\n\
         (spec shapes.f : (-> Int String) (prop q (fn (n) (eq (shapes.f n) \"s\"))))",
    )
    .unwrap();
    let ds = c.rename_namespace("geo", "shapes").unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
    assert_eq!(ds[0].message, "`shapes.f` already has a spec");
    assert!(c.spec_source("shapes.f").is_ok());
    assert!(c.view("geo.f/p").is_ok());
}

#[test]
fn rename_namespace_moves_a_definition_onto_a_name_with_only_a_spec() {
    let mut c = cb();
    c.define(
        "(def geo.h (fn (x) x))\n(spec shapes.h : (-> Int Int) (prop q (fn (n) (eq (shapes.h n) n))))",
    )
    .unwrap();
    let moved = c.rename_namespace("geo", "shapes").unwrap();
    assert_eq!(
        moved,
        vec![(Kind::Term, "geo.h".to_string(), "shapes.h".to_string())]
    );
    let p = &c.props().unwrap()[0];
    assert!(matches!(
        c.implementation(p).unwrap(),
        Implementation::Term(_)
    ));
}

fn names_and_hashes(c: &Codebase) -> Vec<(String, Hash)> {
    c.ls("")
        .unwrap()
        .into_iter()
        .map(|i| (i.name, i.hash))
        .collect()
}

#[test]
fn rename_namespace_rewrites_dependents_outside_it() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define(
        "(data util.Box (util.B geo.Shape))\n\
         (def peek : (-> util.Box Float) (fn (b) (match b ((util.B (geo.Circle r)) r) ((util.B _) 0.0))))\n\
         (spec peek : (-> util.Box Float) (prop p (fn (r) (>=. (peek (util.B (geo.Circle r))) (-. 0.0 1.0)))))\n\
         (law lroot (eq (geo.area (geo.Rect 1.0 2.0)) 2.0))\n\
         (def size : (-> geo.Shape Float) (fn (s) (geo.area s)))\n\
         (spec size : (-> geo.Shape Float) (prop q (fn (r) (>=. (size (geo.Circle r)) 0.0))))",
    )
    .unwrap();
    let before = names_and_hashes(&c);
    c.rename_namespace("geo", "shapes").unwrap();
    let after: Vec<(String, Hash)> = names_and_hashes(&c)
        .into_iter()
        .map(|(n, h)| (n.replace("shapes.", "geo."), h))
        .collect();
    let mut before = before;
    let mut after = after;
    before.sort();
    after.sort();
    assert_eq!(before, after);
    // A new `geo` makes the short names ambiguous, so the views must say which one they mean.
    c.define("(namespace geo)\n(data Shape (Circle Int) (Rect Int))\n(def area 0)")
        .unwrap();
    let src = |n: &str| c.view(n).unwrap().source;
    let want = [
        ("util.Box", "(namespace util)\n(data Box (B shapes.Shape))"),
        (
            "peek",
            "(def peek : (-> Box Float)\n  (fn (b) (match b ((B (shapes.Circle r)) r) ((B _) 0.0))))",
        ),
        (
            "peek/p",
            "(spec peek : (-> Box Float)\n  (prop p (fn (r) (>=. (peek (B (shapes.Circle r))) (-. 0.0 1.0)))))",
        ),
        (
            "lroot",
            "(law lroot (eq (shapes.area (shapes.Rect 1.0 2.0)) 2.0))",
        ),
        (
            "size",
            "(def size : (-> shapes.Shape Float) (fn (s) (shapes.area s)))",
        ),
        (
            "size/q",
            "(spec size : (-> shapes.Shape Float)\n  (prop q (fn (r) (>=. (size (shapes.Circle r)) 0.0))))",
        ),
    ];
    for (n, w) in want {
        assert_eq!(src(n), w, "{n}");
    }
    // Re-checking them all still resolves.
    c.update("shapes.area", "(def area (fn (s) 2.0))").unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_refused_rename_namespace_changes_nothing() {
    let mut c = cb();
    c.define(GEO).unwrap();
    c.define("(data shapes.Odd (shapes.Circle Int))").unwrap();
    c.define("(def total (geo.area (geo.Circle 1.0)))").unwrap();
    let before = names_and_hashes(&c);
    let sources_before = c.sources().unwrap();
    let ds = c.rename_namespace("geo", "shapes").unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
    assert_eq!(ds[0].message, "`shapes.Circle` is already a constructor");
    assert_eq!(names_and_hashes(&c), before);
    assert_eq!(c.sources().unwrap(), sources_before);
}

#[test]
fn rename_namespace_rejects_names_that_are_not_namespaces() {
    let mut c = cb();
    c.define(GEO).unwrap();
    for (old, new) in [
        ("geo/x", "y"),
        ("geo", "y/z"),
        ("geo", "a..b"),
        ("+.", "plus"),
        ("geo", "s#h"),
        ("", "x"),
        ("geo", "two words"),
    ] {
        assert_eq!(
            code(c.rename_namespace(old, new)),
            "store.invalid_name",
            "{old} -> {new}"
        );
    }
}

#[test]
fn rename_namespace_leaves_the_namespaces_own_name_and_atomic_names() {
    let mut c = cb();
    c.define(
        "(def geo (fn (x) x))\n(spec geo : (-> Int Int) (prop p (fn (n) (eq (geo n) n))))\n\
         (def geo.x 2)\n(def a..b 4)\n(def a.c 5)",
    )
    .unwrap();
    assert_eq!(
        c.rename_namespace("geo", "g2").unwrap(),
        vec![(Kind::Term, "geo.x".to_string(), "g2.x".to_string())]
    );
    assert_eq!(
        c.rename_namespace("a", "z").unwrap(),
        vec![(Kind::Term, "a.c".to_string(), "z.c".to_string())]
    );
    let names: Vec<String> = c.ls("").unwrap().into_iter().map(|i| i.name).collect();
    assert_eq!(names, vec!["a..b", "g2.x", "geo", "geo/p", "z.c"]);
    assert_eq!(c.props().unwrap()[0].name, "geo/p");
}

#[test]
fn built_in_names_are_reserved_in_every_namespace() {
    let mut c = cb();
    let refused = |c: &mut Codebase, src: &str| {
        let ds = c.define(src).unwrap_err();
        assert_eq!(ds[0].code, "resolve.reserved_name", "{src}: {ds:?}");
        ds[0].message.clone()
    };
    let m = refused(&mut c, "(namespace geo)\n(data Task (T Int))");
    assert!(m.contains("`geo.Task`"), "{m}");
    refused(&mut c, "(namespace geo)\n(data T (Some Int) (None2))");
    refused(&mut c, "(namespace geo)\n(def print (fn (x) x))");
    refused(&mut c, "(namespace geo)\n(data Option (Nn))");
    refused(&mut c, "(data geo.Option (Nn))");
    refused(&mut c, "(namespace geo)\n(law print (fn (x) (eq x x)))");
    // Ordinary names still work, with a spec on them.
    c.define(
        "(namespace geo)\n(data Shape (Circle Float))\n(def area (fn (s) 1))\n\
         (spec area : (-> Shape Int) (prop one (fn (s) (eq (area s) 1))))",
    )
    .unwrap();
    // The root keeps its own checks and codes.
    assert_eq!(
        code(c.define("(data Task (T Int))")),
        "resolve.duplicate_type"
    );
    assert_eq!(code(c.define("(def print 1)")), "resolve.builtin_name");
}

#[test]
fn short_names_get_full_name_hints() {
    let mut c = cb();
    c.define("(namespace geometry.shapes)\n(def area (fn (x) x))\n(data Shape (Circle Float))")
        .unwrap();
    let hint = |d: alang_syntax::Diagnostic| d.hint.unwrap_or_default();
    let d = c.view("area").map(|_| ()).unwrap_err();
    assert_eq!(d.code, "store.not_found");
    assert_eq!(hint(d), "did you mean `geometry.shapes.area`?");
    // The checker's own hints compare last segments too.
    let d = c.define("(def q (aera 1))").unwrap_err().remove(0);
    assert_eq!(d.code, "resolve.unknown_var");
    assert_eq!(hint(d), "did you mean `geometry.shapes.area`?");
    let d = c.define("(def q (Circel 1.0))").unwrap_err().remove(0);
    assert_eq!(d.code, "resolve.unknown_ctor");
    assert_eq!(hint(d), "did you mean `geometry.shapes.Circle`?");
    let d = c
        .define("(def q : (-> Shpe Int) (fn (x) 1))")
        .unwrap_err()
        .remove(0);
    assert_eq!(d.code, "resolve.unknown_type");
    assert_eq!(hint(d), "did you mean `geometry.shapes.Shape`?");
    // Several names end in it: list them all.
    c.define("(namespace text)\n(def area (fn (x) x))").unwrap();
    let d = c.view("area").map(|_| ()).unwrap_err();
    assert_eq!(hint(d), "did you mean `geometry.shapes.area`, `text.area`?");
}

/// Spec §10: every corpus program, defined under a non-root namespace, exports to sources that
/// import back to the same names and hashes.
#[test]
fn the_corpus_round_trips_under_a_namespace() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../alang-interp/tests/corpus");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "alang"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    for ns in ["app", "app.deep"] {
        for path in &paths {
            let program = std::fs::read_to_string(path).unwrap();
            let at = format!("{ns} {}", path.display());
            let mut a = cb();
            a.define(&format!("(namespace {ns})\n{program}"))
                .unwrap_or_else(|e| panic!("{at}: {e:?}"));
            let sources = a.sources().unwrap();
            let texts: Vec<&str> = sources.iter().map(|s| s.source.as_str()).collect();
            let mut b = cb();
            b.define_batches(&texts)
                .unwrap_or_else(|e| panic!("{at}: re-import: {e:?}"));
            assert_eq!(names_and_hashes(&a), names_and_hashes(&b), "{at}");
        }
    }
}

#[test]
fn a_namespace_holds_only_namespaced_names() {
    let mut c = cb();
    // `geo.++.` would be one atomic name, not a name in `geo`.
    let ds = c
        .define("(namespace geo)\n(def ++. (fn (a b) a))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.bad_segment", "{ds:?}");
    assert!(ds[0].message.contains("`++.`"), "{}", ds[0].message);
    // A namespace directive must be a list of segments.
    for ns in ["a..b", ".a", "a."] {
        assert_eq!(
            code(c.define(&format!("(namespace {ns})\n(def x 1)"))),
            "resolve.bad_segment",
            "{ns}"
        );
    }
    // An atomic name with a `.` is still fine at the root.
    c.define("(def ++. (fn (a b) a))").unwrap();
}

#[test]
fn rename_refuses_a_reserved_namespaced_name() {
    let mut c = cb();
    c.define(GEO).unwrap();
    for (kind, old, new) in [
        (Kind::Term, "geo.area", "geo.print"),
        (Kind::Term, "geo.area", "geo.array-get"),
        (Kind::Data, "geo.Shape", "geo.Task"),
        (Kind::Data, "geo.Shape", "geo.Option"),
        (Kind::Data, "geo.Shape", "geo.Int"),
    ] {
        let ds = c.rename(kind, old, new).unwrap_err();
        assert_eq!(ds[0].code, "resolve.reserved_name", "{new}: {ds:?}");
    }
    assert!(c.view("geo.area").is_ok());
    // Ordinary names are still fine.
    c.rename(Kind::Term, "geo.area", "geo.size").unwrap();
    c.rename(Kind::Data, "geo.Shape", "geo.Form").unwrap();
}

#[test]
fn rename_namespace_keeps_a_locked_rows_approved_source_in_step() {
    let mut c = cb();
    c.define("(namespace geo)\n(def twice (fn (x) (* 2 x)))")
        .unwrap();
    c.define("(law twice-even (fn (x) (eq (% (geo.twice x) 2) 0)))")
        .unwrap();
    c.lock("twice-even").unwrap();
    // The law stays put, so the namespace moves; its approved source follows the new name.
    c.rename_namespace("geo", "num").unwrap();
    let v = c.lock_view(Kind::Law, "twice-even").unwrap().unwrap();
    assert_eq!(v.state, LockState::Locked);
    let approved = v.approved_source.unwrap();
    assert!(approved.contains("num.twice"), "{approved}");
    assert!(!approved.contains("geo.twice"), "{approved}");
    // ...and it is still unchanged when resubmitted as it now stands.
    c.update(
        "twice-even",
        "(use num)\n(law twice-even (fn (x) (eq (% (twice x) 2) 0)))",
    )
    .unwrap();
}

const TWICE: &str = "(namespace geo)\n(def twice (fn (x) (* 2 x)))\n\
    (spec twice : (-> Int Int) (prop even (fn (x) (eq (% (twice x) 2) 0))))\n\
    (law twice-pos (fn (x) (eq (twice 0) 0)))";

/// Every current name with its stored source, to show that nothing moved.
fn snapshot(c: &Codebase) -> Vec<(String, Option<String>)> {
    c.ls("")
        .unwrap()
        .into_iter()
        .map(|i| {
            let src = c.stored_source(i.kind, &i.name).unwrap();
            (i.name, src)
        })
        .collect()
}

fn drift(c: &Codebase) -> Vec<String> {
    c.todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.reason.starts_with("spec.locked_drift"))
        .map(|t| t.name)
        .collect()
}

/// As `rename` refuses a definition with locked properties, so does moving its namespace: the
/// locks would leave the names a human locked (review R2).
#[test]
fn rename_namespace_refuses_while_a_spec_in_it_is_locked() {
    let mut c = cb();
    c.define(TWICE).unwrap();
    c.lock("geo.twice").unwrap();
    let before = snapshot(&c);
    let locks_before = c.locks().unwrap();
    let ds = c.rename_namespace("geo", "shapes").unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(
        ds[0].message.contains("`geo.twice/even`"),
        "{}",
        ds[0].message
    );
    assert_eq!(snapshot(&c), before);
    assert_eq!(c.locks().unwrap(), locks_before);
    assert!(drift(&c).is_empty(), "{:?}", c.todo());
    // Once a human unlocks it, the namespace moves.
    c.unlock("geo.twice").unwrap();
    c.rename_namespace("geo", "shapes").unwrap();
    assert!(c.view("shapes.twice").is_ok());
}

/// A spec whose definition does not exist yet is moved as its rows alone: locked, they refuse
/// the move too, or `geo.f` could then be defined without them.
#[test]
fn rename_namespace_refuses_a_locked_spec_without_a_definition() {
    let mut c = cb();
    c.define("(namespace geo)\n(spec f : (-> Int Int) (prop p (fn (x) (eq (geo.f x) x))))")
        .unwrap();
    c.lock("geo.f").unwrap();
    let before = snapshot(&c);
    let ds = c.rename_namespace("geo", "shapes").unwrap_err();
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(ds[0].message.contains("`geo.f/p`"), "{}", ds[0].message);
    assert_eq!(snapshot(&c), before);
}

#[test]
fn rename_namespace_refuses_while_a_law_in_it_is_locked() {
    let mut c = cb();
    c.define(TWICE).unwrap();
    c.lock("geo.twice-pos").unwrap();
    let before = snapshot(&c);
    let ds = c.rename_namespace("geo", "num").unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(ds[0].message.contains("geo.twice-pos"), "{}", ds[0].message);
    assert_eq!(snapshot(&c), before);
    let names: Vec<String> = c.locks().unwrap().into_iter().map(|l| l.name).collect();
    assert_eq!(names, ["geo.twice-pos"]);
    // Once a human unlocks it, the namespace moves.
    c.unlock("geo.twice-pos").unwrap();
    c.rename_namespace("geo", "num").unwrap();
    assert!(c.view("num.twice-pos").is_ok());
}

#[test]
fn a_locked_law_keeps_a_locked_spec_from_moving_too() {
    let mut c = cb();
    c.define(TWICE).unwrap();
    c.lock("geo.twice").unwrap();
    c.lock("geo.twice-pos").unwrap();
    let before = snapshot(&c);
    let locks_before = c.locks().unwrap();
    let ds = c.rename_namespace("geo", "num").unwrap_err();
    // Both locks refuse the move, each with its own diagnostic.
    assert!(ds.iter().all(|d| d.code == "spec.locked"), "{ds:?}");
    assert!(
        ds.iter().any(|d| d.message.contains("geo.twice-pos")),
        "{ds:?}"
    );
    assert!(
        ds.iter().any(|d| d.message.contains("geo.twice/even")),
        "{ds:?}"
    );
    assert_eq!(snapshot(&c), before);
    assert_eq!(c.locks().unwrap(), locks_before);
}

#[test]
fn rename_namespace_reports_every_locked_law() {
    let mut c = cb();
    c.define(TWICE).unwrap();
    c.define("(namespace geo)\n(law twice-zero (fn (x) (eq (twice 0) 0)))")
        .unwrap();
    c.lock("geo.twice-pos").unwrap();
    c.lock("geo.twice-zero").unwrap();
    let ds = c.rename_namespace("geo", "num").unwrap_err();
    assert_eq!(ds.len(), 2, "{ds:?}");
    assert!(ds.iter().all(|d| d.code == "spec.locked"), "{ds:?}");
    assert!(ds[0].message.contains("geo.twice-pos"), "{ds:?}");
    assert!(ds[1].message.contains("geo.twice-zero"), "{ds:?}");
}

/// Structurally identical data types share one member (names are not hashed), so every name
/// bound to it must work: a spec, annotation, constructor or later definition written with the
/// second name resolves to the same type. (A user's `List` next to `lib.std.list.List`.)
#[test]
fn every_name_of_a_shared_data_member_works() {
    let src = |ns: &str| {
        format!(
            "(namespace {ns})\n(data (Box a) (Box a))\n\
             (spec unbox : (forall (a) (-> (Box a) (! [] a))) (prop p (fn (x) (eq (unbox (Box x)) x))))\n\
             (def unbox (fn (b) (match b ((Box x) x))))"
        )
    };
    let mut c = cb();
    c.define(&src("aa")).unwrap();
    let d = c.define(&src("bb")).unwrap();
    assert_eq!(d.items[0].hash, c.view("aa.Box").unwrap().item.hash);
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    c.define("(def one : (-> (bb.Box Int) Int) (fn (b) (aa.unbox b)))\n(def two (one (bb.Box 2)))")
        .unwrap();
    let env = c.env().unwrap();
    assert!(env.types.contains_key("bb.Box") && env.ctors.contains_key("bb.Box"));
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    // Export and import: every source in one batch, where both types are new.
    let srcs = c.sources().unwrap();
    let texts: Vec<&str> = srcs.iter().map(|s| s.source.as_str()).collect();
    let mut c2 = cb();
    c2.define_batches(&texts).unwrap();
    assert!(c2.todo().unwrap().is_empty(), "{:?}", c2.todo().unwrap());
    for n in ["aa.Box", "bb.Box", "one", "two"] {
        assert_eq!(
            c2.view(n).unwrap().item.hash,
            c.view(n).unwrap().item.hash,
            "{n}"
        );
    }
}

/// A batch type that is structurally a stored one is that type within the batch too, so the
/// batch's code can pass its values to the stored type's users.
#[test]
fn a_batch_type_shares_a_stored_types_member_at_once() {
    let mut c = cb();
    c.define(
        "(namespace aa)\n(data (List a) (Nil) (Cons a (List a)))\n\
         (def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))",
    )
    .unwrap();
    c.define(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (data Wrap (Wrap (List Int)))\n\
         (def three (aa.length (Cons 1 (Cons 2 (Cons 3 (Nil))))))\n\
         (def unwrap (fn (w) (match w ((Wrap xs) (aa.length xs)))))\n\
         (def four (+ 1 (unwrap (Wrap (Cons 1 (Nil))))))",
    )
    .unwrap();
    assert_eq!(
        c.view("List").unwrap().item.hash,
        c.view("aa.List").unwrap().item.hash
    );
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
}

/// The environment names a shared data member by a name outside every library mount when
/// there is one, so user code prints its own names, a library's too.
#[test]
fn a_shared_member_prints_with_the_users_name() {
    let mut lib = cb();
    lib.define(
        "(namespace geo)\n(data (Box a) (Box a))\n(def unbox (fn (b) (match b ((Box x) x))))",
    )
    .unwrap();
    let b = lib.pack("geo", None, Some("1.0.0")).unwrap();
    let mut c = cb();
    c.install(&b, None, "test").unwrap();
    // `zz.Box` sorts after `lib.geo.Box`, and is still preferred.
    let d = c
        .define("(namespace zz)\n(data (Box a) (Box a))\n(def get (fn (b) (match b ((Box x) x))))")
        .unwrap();
    // The batch already names it so, in what define returns.
    let get = d.items.iter().find(|i| i.name == "zz.get").unwrap();
    assert_eq!(get.type_text, "(forall (a) (-> (zz.Box a) a))");
    assert_eq!(
        c.view("lib.geo.unbox").unwrap().item.type_text,
        "(forall (a) (-> (zz.Box a) a))"
    );
    assert_eq!(
        c.view("zz.get").unwrap().item.type_text,
        "(forall (a) (-> (zz.Box a) a))"
    );
}

/// A batch type with data options goes through the data-first pass too, so it shares a stored
/// twin's member (A1.5): its via functions come with the batch's code, and are checked after it.
#[test]
fn a_batch_type_with_options_shares_a_stored_twin() {
    let src = |ns: &str| {
        format!(
            "(namespace {ns})\n(data (L a) (N) (C a (L a)))\n\
             (def bag-of (fn (xs) (Bag xs)))\n\
             (def bag-items (fn (b) (match b ((Bag xs) xs))))\n\
             (data (Bag a) (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (L a)))"
        )
    };
    let mut c = cb();
    c.define(&format!(
        "{}\n(def size (fn (b) (match (bag-items b) ((N) 0) ((C _ _) 1))))",
        src("aa")
    ))
    .unwrap();
    // `bb.Bag` is `aa.Bag` within the batch, so its values go to `aa.size` at once.
    c.define(&format!(
        "{}\n(def one (aa.size (Bag (C 1 (N)))))",
        src("bb")
    ))
    .unwrap();
    assert_eq!(
        c.view("bb.Bag").unwrap().item.hash,
        c.view("aa.Bag").unwrap().item.hash
    );
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
}

/// The data-first pass defers the options' checks; the code pass still makes them, and places
/// each at the type's option.
#[test]
fn a_batch_types_bad_option_is_refused_at_the_option() {
    let mut c = cb();
    let ds = c
        .define("(namespace geo)\n(def mk (fn (n) n))\n(data T (generate-via mk) (T1 Int))")
        .unwrap_err();
    assert!(
        ds.iter().any(|d| d.code == "type.bad_generate_via"
            && d.path.as_deref() == Some("geo.T/generate-via")),
        "{ds:?}"
    );
    let ds = c
        .define("(namespace geo)\n(data T (canonical-via nope) (T1 Int))")
        .unwrap_err();
    assert!(
        ds.iter().any(|d| d.code == "type.bad_canonical_via"
            && d.path.as_deref() == Some("geo.T/canonical-via")),
        "{ds:?}"
    );
}

/// A twin's own via functions are its options, named relative to its namespace (A1.5): a
/// byte-identical `bb.Bag` whose `bb.bag-of` faults and whose `bb.bag-items` is no function is
/// refused, whether its twin is stored or in the same batch, and so is an update that breaks
/// one of them later.
#[test]
fn a_twins_own_via_functions_are_checked() {
    let bag = |ns: &str, of: &str, items: &str| {
        format!(
            "(namespace {ns})\n(data (L a) (N) (C a (L a)))\n\
             (def bag-of {of})\n(def bag-items {items})\n\
             (data (Bag a) (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (L a)))"
        )
    };
    let good = |ns: &str| bag(ns, "(fn (xs) (Bag xs))", "(fn (b) (match b ((Bag xs) xs)))");
    let bad = bag("bb", "(fn (xs) (let ((u (panic \"boom\"))) (Bag xs)))", "5");
    let refused = |ds: Vec<alang_syntax::Diagnostic>| {
        for (code, path) in [
            ("type.bad_generate_via", "bb.Bag/generate-via"),
            ("type.bad_canonical_via", "bb.Bag/canonical-via"),
        ] {
            assert!(
                ds.iter()
                    .any(|d| d.code == code && d.path.as_deref() == Some(path)),
                "{code} {path}: {ds:?}"
            );
        }
        assert!(
            !ds.iter().any(|d| d.message.contains("aa.bag")),
            "only bb's functions are at fault: {ds:?}"
        );
        // The required type is the canonical one's; the message says the two are one type.
        assert!(
            ds.iter()
                .filter(|d| d.code.starts_with("type.bad_"))
                .all(|d| d
                    .message
                    .contains("(`bb.Bag` is the same type as `aa.Bag`)")),
            "{ds:?}"
        );
    };
    // A stored twin.
    let mut c = cb();
    c.define(&good("aa")).unwrap();
    refused(c.define(&bad).unwrap_err());
    // A twin in the same batch.
    let mut c = cb();
    refused(c.define_batches(&[&good("aa"), &bad]).unwrap_err());
    // A later update of a twin's via function.
    let mut c = cb();
    c.define(&good("aa")).unwrap();
    c.define(&good("bb")).unwrap();
    let ds = c
        .update(
            "bb.bag-of",
            "(def bag-of (fn (xs) (let ((u (panic \"boom\"))) (Bag xs))))",
        )
        .unwrap_err();
    assert!(
        ds.iter()
            .any(|d| d.code == "type.bad_generate_via" && d.path.as_deref() == Some("bb.bag-of")),
        "{ds:?}"
    );
}
