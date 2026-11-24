use alang_store::{Codebase, Kind};

pub const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fsort (fn (xs) (isort xs)))
(def two (fn (x y) x))
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag (isort xs))))))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c
}

#[test]
fn a_refines_is_a_law_whose_source_is_the_refines_form() {
    let mut c = cb();
    let d = c.define("(refines agree fsort isort)").unwrap();
    assert_eq!(d.items.len(), 1);
    assert_eq!(
        (
            d.items[0].kind,
            d.items[0].name.as_str(),
            d.items[0].type_text.as_str()
        ),
        (Kind::Law, "agree", "(-> (List Int) Bool)")
    );
    assert_eq!(
        c.view("agree").unwrap().source,
        "(refines agree fsort isort)"
    );
    assert!(
        c.ls("")
            .unwrap()
            .iter()
            .any(|i| i.kind == Kind::Law && i.name == "agree")
    );
    let deps: Vec<String> = c
        .dependencies("agree")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert!(
        deps.contains(&"fsort".to_string()) && deps.contains(&"isort".to_string()),
        "{deps:?}"
    );
}

#[test]
fn the_refines_tag_is_hashed() {
    let mut c = cb();
    let r = c.define("(refines agree fsort isort)").unwrap().items[0].hash;
    let l = c
        .define("(law agree-law (fn (x1) (eq (fsort x1) (isort x1))))")
        .unwrap()
        .items[0]
        .hash;
    assert_ne!(r, l, "the surface form is part of the hash");
    // The two elaborate to the same body, so only the tag separates the hashes.
    let body = |h| c.term_group(&h).unwrap().remove(0).body;
    assert_eq!(body(r), body(l));
    // Deterministic: the same refines in another image has the same hash.
    let mut c2 = cb();
    assert_eq!(
        c2.define("(refines agree fsort isort)").unwrap().items[0].hash,
        r
    );
}

#[test]
fn via_refines_are_stored() {
    let mut c = cb();
    c.define("(refines bagged bag-sort isort via unbag)")
        .unwrap();
    assert_eq!(
        c.view("bagged").unwrap().source,
        "(refines bagged bag-sort isort via unbag)"
    );
    let deps: Vec<String> = c
        .dependencies("bagged")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert!(deps.contains(&"unbag".to_string()), "{deps:?}");
}

#[test]
fn errors_are_refused_and_change_nothing() {
    let mut c = cb();
    for (src, code) in [
        ("(refines a two isort)", "refines.arity"),
        (
            "(refines a fsort isort when unbag)",
            "refines.when_without_via",
        ),
        ("(refines a nope isort)", "resolve.unknown_var"),
        ("(refines a bag-sort isort)", "type.mismatch"),
        ("(refines fsort fsort isort)", "store.name_exists"),
        ("(refines a fsort isort via unbag)", "refines.via_unused"),
    ] {
        let ds = c.define(src).unwrap_err();
        assert_eq!(ds[0].code, code, "{src}: {ds:#?}");
    }
    assert!(c.view("a").is_err());
}

#[test]
fn a_law_can_become_a_refines_and_back() {
    let mut c = cb();
    c.define("(law agree (fn (xs) (eq (fsort xs) (isort xs))))")
        .unwrap();
    c.update("agree", "(refines agree fsort isort)").unwrap();
    assert_eq!(
        c.view("agree").unwrap().source,
        "(refines agree fsort isort)"
    );
    c.update("agree", "(law agree (fn (xs) true))").unwrap();
    assert_eq!(
        c.view("agree").unwrap().source,
        "(law agree (fn (xs) true))"
    );
}

#[test]
fn old_versions_print_their_own_form() {
    let mut c = cb();
    let h = c.define("(refines agree fsort isort)").unwrap().items[0].hash;
    c.update("agree", "(refines agree isort fsort)").unwrap();
    let old = c.view(&format!("agree#{}", h.short())).unwrap();
    assert_eq!(old.source, "(refines agree fsort isort)");
}

const SORTING: &str = "(namespace sorting)
(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fsort (fn (xs) (isort xs)))
(refines agree fsort isort)
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def bag-ok? (fn (b) true))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag (isort xs))))))
(refines bagged bag-sort isort via unbag when bag-ok?)";

fn sorting() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SORTING).unwrap();
    c
}

fn law_source(c: &Codebase, name: &str) -> String {
    c.sources()
        .unwrap()
        .into_iter()
        .find(|s| s.kind == Kind::Law && s.name == name)
        .unwrap()
        .source
}

#[test]
fn a_refines_in_a_namespace_shows_short_names_under_the_header() {
    let c = sorting();
    let item = c.view("sorting.agree").unwrap();
    assert_eq!(
        (item.item.kind, item.item.name.as_str()),
        (Kind::Law, "sorting.agree")
    );
    let shown = "(namespace sorting)\n(refines agree fsort isort)";
    assert_eq!(item.source, shown);
    assert_eq!(law_source(&c, "sorting.agree"), shown);
    // Stored fully qualified.
    assert_eq!(
        c.stored_source(Kind::Law, "sorting.agree")
            .unwrap()
            .unwrap(),
        "(refines sorting.agree sorting.fsort sorting.isort)"
    );
    // `via` and `when` are qualified and shortened too.
    assert_eq!(
        c.stored_source(Kind::Law, "sorting.bagged")
            .unwrap()
            .unwrap(),
        "(refines sorting.bagged sorting.bag-sort sorting.isort via sorting.unbag when sorting.bag-ok?)"
    );
    assert_eq!(
        c.view("sorting.bagged").unwrap().source,
        "(namespace sorting)\n(refines bagged bag-sort isort via unbag when bag-ok?)"
    );
    let deps: Vec<String> = c
        .dependencies("sorting.agree")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert!(
        deps.contains(&"sorting.fsort".to_string()) && deps.contains(&"sorting.isort".to_string()),
        "{deps:?}"
    );
}

fn dep_names(c: &Codebase, name: &str) -> Vec<String> {
    let mut deps: Vec<String> = c
        .dependencies(name)
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    deps.sort();
    deps
}

#[test]
fn a_root_refines_names_namespaced_definitions_in_full() {
    let mut c = sorting();
    c.define("(refines agree2 sorting.fsort sorting.isort)")
        .unwrap();
    // As for any law, `view` shortens a name as far as it stays unambiguous.
    assert_eq!(
        c.view("agree2").unwrap().source,
        "(refines agree2 fsort isort)"
    );
    assert_eq!(
        dep_names(&c, "agree2"),
        vec!["sorting.List", "sorting.fsort", "sorting.isort"]
    );
    // Once a bare name would be ambiguous, it is shown qualified.
    c.define("(namespace other)\n(def fsort (fn (xs) xs))\n(def isort (fn (xs) xs))")
        .unwrap();
    let shown = "(refines agree2 sorting.fsort sorting.isort)";
    assert_eq!(c.view("agree2").unwrap().source, shown);
    assert_eq!(law_source(&c, "agree2"), shown);
}

#[test]
fn rename_namespace_moves_a_refines() {
    let mut c = sorting();
    c.define("(refines agree2 sorting.fsort sorting.isort)")
        .unwrap();
    let moved = c.rename_namespace("sorting", "sorts").unwrap();
    assert!(
        moved.contains(&(
            Kind::Law,
            "sorting.agree".to_string(),
            "sorts.agree".to_string()
        )),
        "{moved:?}"
    );
    assert_eq!(
        c.view("sorts.agree").unwrap().source,
        "(namespace sorts)\n(refines agree fsort isort)"
    );
    assert_eq!(
        c.stored_source(Kind::Law, "sorts.bagged").unwrap().unwrap(),
        "(refines sorts.bagged sorts.bag-sort sorts.isort via sorts.unbag when sorts.bag-ok?)"
    );
    assert_eq!(
        dep_names(&c, "agree2"),
        vec!["sorts.List", "sorts.fsort", "sorts.isort"]
    );
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_via_that_maps_nothing_is_refused_and_changes_nothing() {
    let mut c = cb();
    let before = c.sources().unwrap().len();
    let ds = c
        .define("(refines plain fsort isort via unbag)")
        .unwrap_err();
    assert_eq!(ds[0].code, "refines.via_unused", "{ds:#?}");
    assert!(c.view("plain").is_err());
    assert_eq!(c.sources().unwrap().len(), before);
}

#[test]
fn define_and_update_report_the_mapped_positions() {
    use alang_store::Refinement;
    let mut c = cb();
    let d = c
        .define("(refines bagged bag-sort isort via unbag)\n(refines agree fsort isort)")
        .unwrap();
    assert_eq!(
        d.refines,
        vec![
            Refinement {
                law: "bagged".into(),
                mapped: vec!["argument 1".into(), "result".into()]
            },
            Refinement {
                law: "agree".into(),
                mapped: vec![]
            },
        ]
    );
    assert!(c.define("(def plain 1)").unwrap().refines.is_empty());
    let u = c.update("agree", "(refines agree isort fsort)").unwrap();
    assert_eq!(
        u.refines,
        vec![Refinement {
            law: "agree".into(),
            mapped: vec![]
        }]
    );
    assert!(
        c.update("fsort", "(def fsort (fn (xs) xs))")
            .unwrap()
            .refines
            .is_empty()
    );
}

#[test]
fn rename_namespace_refuses_while_a_refines_in_it_is_locked() {
    let mut c = sorting();
    c.lock("sorting.agree").unwrap();
    let snapshot = |c: &Codebase| -> Vec<(String, Option<String>)> {
        c.ls("")
            .unwrap()
            .into_iter()
            .map(|i| {
                let src = c.stored_source(i.kind, &i.name).unwrap();
                (i.name, src)
            })
            .collect()
    };
    let before = snapshot(&c);
    let ds = c.rename_namespace("sorting", "sorts").unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(ds[0].message.contains("sorting.agree"), "{}", ds[0].message);
    assert_eq!(snapshot(&c), before);
    assert_eq!(
        c.view("sorting.agree").unwrap().source,
        "(namespace sorting)\n(refines agree fsort isort)"
    );
    let names: Vec<String> = c.locks().unwrap().into_iter().map(|l| l.name).collect();
    assert_eq!(names, ["sorting.agree"]);
}
