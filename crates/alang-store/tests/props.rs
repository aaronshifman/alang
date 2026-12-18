use alang_store::{CheckRecord, Implementation};
use alang_store::{Codebase, Kind};

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))";
const REV_SPEC: &str = "(spec rev : (forall (a) (-> (List a) (List a))) \
    (prop twice (fn (xs) (eq (rev (rev xs)) xs))))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(LIST).unwrap();
    c
}

fn err(c: &mut Codebase, src: &str) -> (String, Option<String>) {
    let ds = c.define(src).unwrap_err();
    (ds[0].code.clone(), ds[0].path.clone())
}

#[test]
fn a_spec_can_come_before_its_definition() {
    let mut c = cb();
    let d = c.define(REV_SPEC).unwrap();
    assert_eq!(d.items.len(), 1);
    assert_eq!(d.items[0].kind, Kind::Spec);
    assert_eq!(d.items[0].name, "rev/twice");
    assert!(
        d.items[0].type_text.ends_with("Bool)"),
        "{}",
        d.items[0].type_text
    );
}

#[test]
fn a_specs_hash_does_not_depend_on_the_implementation() {
    let mut c = cb();
    let h = c.define(REV_SPEC).unwrap().items[0].hash;
    c.define("(def rev (fn (xs) xs))").unwrap();
    c.update("rev", "(def rev (fn (ys) (match ys ((Nil) (Nil)) (_ ys))))")
        .unwrap();
    let log = c.history("rev/twice").unwrap();
    assert_eq!(log.len(), 1);
    assert_eq!(log[0].new.unwrap().hash, h);
}

#[test]
fn laws_are_dependents_of_what_they_use() {
    let mut c = cb();
    c.define("(def double (fn (x) (+ x x)))\n(law double-even (fn (x) (eq (% (double x) 2) 0)))")
        .unwrap();
    let deps = c.dependents("double").unwrap();
    assert_eq!(deps.len(), 1);
    assert_eq!(
        (deps[0].kind, deps[0].name.as_str()),
        (Kind::Law, "double-even")
    );
}

#[test]
fn property_errors() {
    let mut c = cb();
    assert_eq!(
        err(&mut c, "(law l (fn (x) (+ x 1)))"),
        ("type.mismatch".into(), Some("l/body".into()))
    );
    assert_eq!(
        err(&mut c, "(law f (fn (g) (eq (g 1) 1)))").0,
        "check.ungeneratable"
    );
    let (code, path) = err(
        &mut c,
        "(spec rev : (-> (List Int) (List Int)) (prop p (fn (xs) (rev 1))))",
    );
    assert_eq!(code, "type.mismatch");
    let path = path.unwrap();
    assert!(path.starts_with("rev/p/body/"), "{path}");
    assert!(!path.contains("let-body"), "{path}");
    assert_eq!(
        err(&mut c, "(spec f : (Foo Int) (prop p (fn () true)))"),
        ("resolve.unknown_type".into(), Some("f/type".into()))
    );
}

#[test]
fn names_must_be_new() {
    let mut c = cb();
    c.define(REV_SPEC).unwrap();
    assert_eq!(err(&mut c, REV_SPEC).0, "store.name_exists");
    c.define("(law t true)").unwrap();
    assert_eq!(err(&mut c, "(law t false)").0, "store.name_exists");
    assert_eq!(
        err(&mut c, "(law u true)\n(law u false)").0,
        "store.name_exists"
    );
}

#[test]
fn code_and_properties_in_one_batch() {
    let mut c = cb();
    let d = c
        .define(&format!("(def rev (fn (xs) xs))\n{REV_SPEC}"))
        .unwrap();
    let kinds: Vec<Kind> = d.items.iter().map(|i| i.kind).collect();
    assert_eq!(kinds, [Kind::Term, Kind::Spec]);
}

fn collision(order_law_first: bool) {
    let mut c = cb();
    c.define("(def double (fn (x) (+ x x)))").unwrap();
    let law = "(law z (fn (x) (eq (double x) 0)))";
    let def = "(def isz (fn (x) (eq (double x) 0)))";
    let (a, b) = if order_law_first {
        (law, def)
    } else {
        (def, law)
    };
    c.define(a).unwrap();
    c.define(b).unwrap();
    let deps: Vec<(Kind, String)> = c
        .dependents("double")
        .unwrap()
        .into_iter()
        .map(|d| (d.kind, d.name))
        .collect();
    assert!(deps.contains(&(Kind::Law, "z".into())), "{deps:?}");
    assert!(deps.contains(&(Kind::Term, "isz".into())), "{deps:?}");
    let u = c.update("double", "(def double (fn (x) (* 2 x)))").unwrap();
    let moved: Vec<(Kind, &str)> = u.moved.iter().map(|m| (m.kind, m.name.as_str())).collect();
    assert!(moved.contains(&(Kind::Term, "isz")), "{moved:?}");
    assert!(moved.contains(&(Kind::Law, "z")), "{moved:?}");
}

#[test]
fn a_law_and_a_definition_with_the_same_body_stay_apart() {
    collision(true);
}

#[test]
fn a_definition_and_a_law_with_the_same_body_stay_apart() {
    collision(false);
}

#[test]
fn hash_in_a_property_name_is_rejected() {
    let mut c = cb();
    assert_eq!(
        err(&mut c, "(spec f : (-> Int Int) (prop a#b (fn () true)))").0,
        "store.invalid_name"
    );
}

#[test]
fn a_law_cannot_reuse_a_definitions_name() {
    let mut c = cb();
    c.define("(def d 1)").unwrap();
    assert_eq!(err(&mut c, "(law d true)").0, "store.name_exists");
}

#[test]
fn specs_and_laws_are_listed_and_viewed() {
    let mut c = cb();
    c.define(&format!("{REV_SPEC}\n(law t true)")).unwrap();
    let names: Vec<(Kind, String)> = c
        .ls("")
        .unwrap()
        .into_iter()
        .map(|i| (i.kind, i.name))
        .collect();
    assert!(names.contains(&(Kind::Spec, "rev/twice".into())));
    assert!(names.contains(&(Kind::Law, "t".into())));
    let v = c.view("rev/twice").unwrap();
    assert_eq!(v.item.kind, Kind::Spec);
    assert!(v.source.starts_with("(spec rev : "), "{}", v.source);
    assert!(v.item.type_text.ends_with("Bool)"), "{}", v.item.type_text);
}

#[test]
fn sources_merge_a_specs_properties() {
    let mut c = cb();
    c.define(
        "(spec f : (-> Int Int) (prop b (fn (x) (eq (f x) x))) (prop a (fn () true)))\n(law t true)",
    )
    .unwrap();
    let s = c.sources().unwrap();
    let spec = s.iter().find(|s| s.kind == Kind::Spec).unwrap();
    assert_eq!(spec.name, "f");
    assert_eq!(
        spec.source,
        "(spec f : (-> Int Int) (prop a (fn () true)) (prop b (fn (x) (eq (f x) x))))"
    );
    assert!(
        s.iter()
            .any(|s| s.kind == Kind::Law && s.source == "(law t true)")
    );
    assert_eq!(
        c.spec_source("f").unwrap().as_deref(),
        Some(spec.source.as_str())
    );
}

#[test]
fn implementations_and_conformance() {
    let mut c = cb();
    c.define(REV_SPEC).unwrap();
    let p = c.props().unwrap().remove(0);
    assert_eq!((p.kind, p.target.as_deref()), (Kind::Spec, Some("rev")));
    assert_eq!(c.implementation(&p).unwrap(), Implementation::Missing);
    c.define("(def rev : (-> (List Int) (List Int)) (fn (xs) xs))")
        .unwrap();
    assert!(matches!(
        c.implementation(&p).unwrap(),
        Implementation::Mismatch { .. }
    ));
    c.update("rev", "(def rev (fn (xs) xs))").unwrap();
    c.define("(law t (fn (n) (eq n n)))").unwrap();
    let all = c.props().unwrap();
    let one_by_one: Vec<_> = all.iter().map(|p| c.implementation(p).unwrap()).collect();
    assert_eq!(c.implementations(&all).unwrap(), one_by_one);
    assert_eq!(one_by_one[1], Implementation::Law);
    let m = c.view("rev").unwrap().item;
    assert_eq!(
        c.implementation(&p).unwrap(),
        Implementation::Term(alang_store::MemberRef {
            hash: m.hash,
            idx: m.idx
        })
    );
}

/// `implementations` resolves each spec once and shares it among the spec's properties; the
/// answers must still match resolving each property alone, across several specs and laws.
#[test]
fn implementations_are_shared_per_spec() {
    let mut c = cb();
    c.define(
        "(def ok (fn (xs) xs))
         (def bad : (-> (List Int) (List Int)) (fn (xs) xs))
         (spec ok : (forall (a) (-> (List a) (List a)))
           (prop a (fn (xs) (eq (ok xs) xs))) (prop b (fn (xs) (eq (ok (ok xs)) xs))))
         (spec bad : (forall (a) (-> (List a) (List a)))
           (prop a (fn (xs) (eq (bad xs) xs))) (prop b (fn (xs) (eq (bad (bad xs)) xs))))
         (spec gone : (forall (a) (-> (List a) (List a)))
           (prop a (fn (xs) (eq (gone xs) xs))) (prop b (fn (xs) (eq (gone (gone xs)) xs))))
         (law l (fn (n) (eq n n)))",
    )
    .unwrap();
    let all = c.props().unwrap();
    assert_eq!(all.len(), 7);
    let one_by_one: Vec<_> = all.iter().map(|p| c.implementation(p).unwrap()).collect();
    assert_eq!(c.implementations(&all).unwrap(), one_by_one);
    let kinds: Vec<&str> = one_by_one
        .iter()
        .map(|i| match i {
            Implementation::Law => "law",
            Implementation::Missing => "missing",
            Implementation::Mismatch { .. } => "mismatch",
            Implementation::Effectful { .. } => "effectful",
            Implementation::Term(_) => "term",
        })
        .collect();
    assert_eq!(
        kinds,
        [
            "mismatch", "mismatch", "missing", "missing", "term", "term", "law"
        ]
    );
}

#[test]
fn todo_is_derived_from_check_results() {
    let mut c = cb();
    c.define(REV_SPEC).unwrap();
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Spec, "rev"));
    assert!(todo[0].reason.starts_with("spec.unimplemented"));
    c.define("(def rev (fn (xs) xs))").unwrap();
    assert!(c.todo().unwrap().is_empty());
    let p = c.props().unwrap().remove(0);
    let Implementation::Term(m) = c.implementation(&p).unwrap() else {
        panic!()
    };
    c.record_check(&CheckRecord {
        prop: p.member,
        implementation: Some(m),
        status: "failed".into(),
        trials: 3,
        seed: 1,
        counterexample: Some("[\"(Nil)\"]".into()),
        fault: None,
        discarded: None,
        evidence: "sampled".into(),
        bound: None,
        complete: false,
        generator: 0,
    })
    .unwrap();
    let todo = c.todo().unwrap();
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Term, "rev"));
    assert_eq!(todo[0].reason, "spec.failed: rev/twice");
    // Derived entries do not block export.
    c.sources().unwrap();
    assert_eq!(
        c.check_record(p.member, Some(m)).unwrap().unwrap().trials,
        3
    );
    c.remember_counterexample(p.member, "[0]").unwrap();
    assert_eq!(c.counterexamples(p.member).unwrap(), vec!["[0]"]);
}

#[test]
fn a_law_cannot_share_a_name_with_a_definition_in_the_same_batch() {
    let mut c = cb();
    assert_eq!(
        err(&mut c, "(def d 1)\n(law d true)").0,
        "store.name_exists"
    );
}

#[test]
fn a_definition_cannot_take_an_existing_laws_name() {
    let mut c = cb();
    c.define("(law e true)").unwrap();
    assert_eq!(err(&mut c, "(def e 1)").0, "store.name_exists");
}

#[test]
fn a_term_cannot_be_renamed_onto_a_laws_name() {
    let mut c = cb();
    c.define("(law e true)\n(def d 1)").unwrap();
    let ds = c.rename(Kind::Term, "d", "e").unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
}

fn failed(
    c: &mut Codebase,
    p: &alang_store::PropInfo,
    m: Option<alang_store::MemberRef>,
    status: &str,
) {
    c.record_check(&CheckRecord {
        prop: p.member,
        implementation: m,
        status: status.into(),
        trials: 1,
        seed: 1,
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

fn term_impl(c: &Codebase, p: &alang_store::PropInfo) -> alang_store::MemberRef {
    let Implementation::Term(m) = c.implementation(p).unwrap() else {
        panic!("no implementation")
    };
    m
}

#[test]
fn a_spec_propertys_type_hides_the_implementation() {
    let mut c = cb();
    let d = c.define(REV_SPEC).unwrap();
    assert_eq!(d.items[0].type_text, "(-> (List Int) Bool)");
    assert_eq!(
        c.view("rev/twice").unwrap().item.type_text,
        "(-> (List Int) Bool)"
    );
    c.define("(law t true)").unwrap();
    assert_eq!(c.view("t").unwrap().item.type_text, "Bool");
    let ds = c
        .define("(spec g : (-> Int Int) (prop bad (fn (x) x)))")
        .unwrap_err();
    assert!(
        ds[0].message.contains("has type (forall (a) (-> a a))"),
        "{}",
        ds[0].message
    );
}

#[test]
fn a_law_and_a_spec_row_cannot_share_a_name() {
    let mut c = cb();
    c.define("(spec f : (-> Int Int) (prop a (fn () true)))")
        .unwrap();
    assert_eq!(err(&mut c, "(law f/a true)").0, "store.name_exists");
    assert_eq!(
        err(
            &mut c,
            "(spec h : (-> Int Int) (prop a (fn () true)))\n(law h/a true)"
        )
        .0,
        "store.name_exists"
    );
    c.define("(law g/b true)").unwrap();
    assert_eq!(
        err(&mut c, "(spec g : (-> Int Int) (prop b (fn () true)))").0,
        "store.name_exists"
    );
}

#[test]
fn a_type_mismatch_is_a_todo_entry() {
    let mut c = cb();
    c.define("(spec f : (forall (a) (-> a a)) (prop p (fn () true)))")
        .unwrap();
    c.define("(def f (fn (x) 1))").unwrap();
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Term, "f"));
    assert!(
        todo[0].reason.starts_with("spec.type_mismatch"),
        "{}",
        todo[0].reason
    );
}

#[test]
fn a_failing_law_is_a_todo_entry_for_the_law() {
    let mut c = cb();
    c.define("(law t true)").unwrap();
    let p = c.props().unwrap().remove(0);
    failed(&mut c, &p, None, "failed");
    let todo = c.todo().unwrap();
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Law, "t"));
    assert_eq!(todo[0].reason, "spec.failed: t");
}

#[test]
fn budget_exceeded_counts_as_failed_and_passed_does_not() {
    let mut c = cb();
    c.define("(spec f : (-> Int Int) (prop a (fn () true)) (prop b (fn () (eq 1 1))))")
        .unwrap();
    c.define("(def f (fn (x) x))").unwrap();
    let ps = c.props().unwrap();
    let m = term_impl(&c, &ps[0]);
    failed(&mut c, &ps[0], Some(m), "passed");
    assert!(c.todo().unwrap().is_empty());
    failed(&mut c, &ps[1], Some(m), "budget_exceeded");
    assert_eq!(c.todo().unwrap()[0].reason, "spec.failed: f/b");
    failed(&mut c, &ps[0], Some(m), "failed");
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!(todo[0].reason, "spec.failed: f/a, f/b");
}

#[test]
fn an_old_failure_does_not_show_after_the_implementation_changes() {
    let mut c = cb();
    c.define(REV_SPEC).unwrap();
    c.define("(def rev (fn (xs) xs))").unwrap();
    let p = c.props().unwrap().remove(0);
    let m = term_impl(&c, &p);
    failed(&mut c, &p, Some(m), "failed");
    assert_eq!(c.todo().unwrap().len(), 1);
    c.update("rev", "(def rev (fn (ys) (match ys ((Nil) (Nil)) (_ ys))))")
        .unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn updating_a_spec_replaces_its_properties() {
    let mut c = cb();
    c.define(
        "(def k (fn () true))\n\
         (spec f : (-> Int Int) (prop a (fn () true)) (prop b (fn () (k))))",
    )
    .unwrap();
    // A helper's type change puts `f/b` in todo.
    let u = c.update("k", "(def k (fn () 1))").unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Spec && t.name == "f/b"),
        "{:?}",
        u.todo
    );
    let u = c
        .update(
            "f",
            "(spec f : (-> Int Int) (prop a (fn () false)) (prop c (fn () true)))",
        )
        .unwrap();
    let moved: Vec<&str> = u.moved.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(moved, ["f/a", "f/c"]);
    assert_eq!(c.history("f/b").unwrap().last().unwrap().new, None);
    assert!(
        !c.todo().unwrap().iter().any(|t| t.name == "f/b"),
        "{:?}",
        c.todo().unwrap()
    );
    let rows: Vec<String> = c.props().unwrap().into_iter().map(|p| p.name).collect();
    assert_eq!(rows, ["f/a", "f/c"]);
    assert_eq!(
        c.spec_source("f").unwrap().unwrap(),
        "(spec f : (-> Int Int) (prop a (fn () false)) (prop c (fn () true)))"
    );
    let ds = c
        .update("g", "(spec g : Int (prop a (fn () true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.not_found");
    c.define("(law t true)").unwrap();
    let u = c.update("t", "(law t (eq 1 1))").unwrap();
    assert_eq!(u.moved[0].kind, Kind::Law);
}

#[test]
fn updating_a_spec_checks_its_new_property_names() {
    let mut c = cb();
    c.define("(spec f : (-> Int Int) (prop a (fn () true)))\n(law f/b true)")
        .unwrap();
    let ds = c
        .update("f", "(spec f : (-> Int Int) (prop b (fn () true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
    let ds = c
        .update("f", "(spec f : (-> Int Int) (prop a#1 (fn () true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.invalid_name");
    assert_eq!(c.history("f/a").unwrap().len(), 1);
}

#[test]
fn helpers_moving_move_laws_and_specs() {
    let mut c = cb();
    c.define(
        "(def double (fn (x) (+ x x)))\n(law double-even (fn (x) (eq (% (double x) 2) 0)))\n\
         (spec h : (-> Int Int) (prop p (fn (x) (eq (h x) (double x)))))",
    )
    .unwrap();
    let u = c.update("double", "(def double (fn (x) (* 2 x)))").unwrap();
    let moved: Vec<(Kind, &str)> = u.moved.iter().map(|m| (m.kind, m.name.as_str())).collect();
    assert!(moved.contains(&(Kind::Law, "double-even")), "{moved:?}");
    assert!(moved.contains(&(Kind::Spec, "h/p")), "{moved:?}");
    // A type change breaks the law, which goes to todo.
    let u = c
        .update("double", "(def double (fn (x) (Cons x (Nil))))")
        .unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Law && t.name == "double-even")
    );
}

#[test]
fn updating_a_data_type_moves_the_specs_that_mention_it() {
    let mut c = cb();
    c.define(
        "(data (Box a) (MkBox a))\n(def unbox (fn (b) (match b ((MkBox x) x))))\n\
         (spec unbox : (forall (a) (-> (Box a) a)) (prop p (fn (x) (eq (unbox (MkBox x)) x))))",
    )
    .unwrap();
    let u = c.update("Box", "(data (Box a) (MkBox a) (Empty))").unwrap();
    let moved: Vec<(Kind, &str)> = u.moved.iter().map(|m| (m.kind, m.name.as_str())).collect();
    assert!(moved.contains(&(Kind::Spec, "unbox/p")), "{moved:?}");
    // `unbox`'s match is no longer exhaustive; its spec moves regardless.
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Term && t.name == "unbox"),
        "{:?}",
        u.todo
    );
}

#[test]
fn stale_names_hide_their_cached_failures() {
    // The specified definition is in todo.
    let mut c = cb();
    c.define(
        "(def g (fn (x) x))\n(def f (fn (x) (g x)))\n\
         (spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))",
    )
    .unwrap();
    let p = c.props().unwrap().remove(0);
    let m = term_impl(&c, &p);
    c.update("g", "(def g (fn (x) true))").unwrap();
    failed(&mut c, &p, Some(m), "failed");
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1, "{todo:?}");
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Term, "f"));
    assert!(!todo[0].reason.starts_with("spec."), "{}", todo[0].reason);

    // The spec's property is in todo.
    let mut c = cb();
    c.define(
        "(def h (fn (x) x))\n(def f (fn (x) x))\n\
         (spec f : (-> Int Int) (prop p (fn (x) (eq (f x) (h x)))))",
    )
    .unwrap();
    let p = c.props().unwrap().remove(0);
    let m = term_impl(&c, &p);
    let u = c.update("h", "(def h (fn (x) true))").unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Spec && t.name == "f/p"),
        "{:?}",
        u.todo
    );
    failed(&mut c, &p, Some(m), "failed");
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1, "{todo:?}");
    assert_eq!((todo[0].kind, todo[0].name.as_str()), (Kind::Spec, "f/p"));
}

#[test]
fn a_spec_cannot_target_a_laws_name() {
    let mut c = cb();
    c.define("(law t true)").unwrap();
    assert_eq!(
        err(&mut c, "(spec t : Int (prop p (fn () true)))").0,
        "store.name_exists"
    );
    assert_eq!(
        err(&mut c, "(law u true)\n(spec u : Int (prop p (fn () true)))").0,
        "store.name_exists"
    );
    // Nor may a law take the name of a spec's target.
    c.define("(spec v : Int (prop p (fn () true)))").unwrap();
    assert_eq!(err(&mut c, "(law v true)").0, "store.name_exists");
}

#[test]
fn renaming_carries_specs_and_rewrites_properties() {
    let mut c = cb();
    c.define(&format!(
        "(def rev (fn (xs) xs))\n(def id (fn (x) x))\n{REV_SPEC}\n(law l (eq (id 1) 1))"
    ))
    .unwrap();
    c.rename(Kind::Term, "rev", "reverse").unwrap();
    let v = c.view("reverse/twice").unwrap();
    assert!(v.source.starts_with("(spec reverse : "), "{}", v.source);
    assert!(v.source.contains("(reverse (reverse xs))"), "{}", v.source);
    assert!(c.view("rev/twice").is_err());
    c.rename(Kind::Term, "id", "same").unwrap();
    assert_eq!(c.view("l").unwrap().source, "(law l (eq (same 1) 1))");
    c.rename(Kind::Data, "List", "Seq").unwrap();
    assert!(c.view("reverse/twice").unwrap().source.contains("(Seq a)"));
}

#[test]
fn renaming_into_a_specs_own_name_is_a_capture() {
    let mut c = cb();
    c.define("(def h (fn (x) x))\n(spec g : (-> Int Int) (prop p (fn (x) (eq (g x) (h x)))))")
        .unwrap();
    let ds = c.rename(Kind::Term, "h", "g").unwrap_err();
    assert_eq!(ds[0].code, "store.rename_capture");
}

#[test]
fn renaming_onto_a_name_with_a_spec_fails_when_both_have_specs() {
    let mut c = cb();
    c.define(
        "(def f (fn (x) x))\n(spec f : (-> Int Int) (prop a (fn () true)))\n\
         (spec g : (-> Int Int) (prop b (fn () true)))",
    )
    .unwrap();
    let ds = c.rename(Kind::Term, "f", "g").unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
}

#[test]
fn renaming_onto_a_laws_spec_row_name_fails() {
    let mut c = cb();
    c.define(&format!(
        "(def rev (fn (xs) xs))\n{REV_SPEC}\n(law reverse/twice true)"
    ))
    .unwrap();
    let ds = c.rename(Kind::Term, "rev", "reverse").unwrap_err();
    assert_eq!(ds[0].code, "store.name_exists");
    assert!(c.view("rev/twice").is_ok());
    assert_eq!(c.view("reverse/twice").unwrap().item.kind, Kind::Law);
}

#[test]
fn a_spec_rows_todo_follows_a_rename() {
    let mut c = cb();
    c.define(
        "(def h (fn (x) x))\n(def f (fn (x) x))\n\
         (spec f : (-> Int Int) (prop p (fn (x) (eq (f x) (h x)))))",
    )
    .unwrap();
    c.update("h", "(def h (fn (x) true))").unwrap();
    c.rename(Kind::Term, "f", "g").unwrap();
    let todo: Vec<(Kind, String)> = c
        .todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.kind, t.name))
        .collect();
    assert_eq!(todo, [(Kind::Spec, "g/p".to_string())]);
}

#[test]
fn renaming_a_data_type_rewrites_a_laws_annotations() {
    let mut c = cb();
    c.define(
        "(data (Box a) (MkBox a))\n(def k (fn (x) x))\n\
         (law l (fn (x) (match (the (Box Int) (MkBox (k x))) ((MkBox y) (eq y x)))))",
    )
    .unwrap();
    c.rename(Kind::Data, "Box", "Crate").unwrap();
    let src = c.view("l").unwrap().source;
    assert!(src.contains("(the (Crate Int)"), "{src}");
    let u = c.update("k", "(def k (fn (x) (+ x 0)))").unwrap();
    assert!(
        u.moved.iter().any(|m| m.kind == Kind::Law && m.name == "l"),
        "{:?}",
        u.moved
    );
    assert!(u.todo.is_empty(), "{:?}", u.todo);
}

#[test]
fn a_spec_on_a_built_in_is_refused() {
    let mut c = cb();
    let ds = c
        .define("(spec not : (-> Bool Bool) (prop flips (fn (b) (eq (not (not b)) b))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.invalid_name");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("built-ins cannot be redefined, so no definition could implement this spec")
    );
    assert!(c.props().unwrap().is_empty());
}

#[test]
fn a_spec_on_an_io_built_in_is_refused() {
    let mut c = cb();
    let ds = c
        .define("(spec read-file : (-> String (Result String IoError)) (prop p (fn (s) true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "store.invalid_name");
    assert!(c.props().unwrap().is_empty());
}

#[test]
fn specs_and_laws_take_no_notes_and_a_rename_carries_the_definitions() {
    let mut c = cb();
    c.define(&format!(
        "(def rev (fn (xs) xs))\n{REV_SPEC}\n(law rev-id (fn (xs) (eq (rev xs) (rev (the (List Int) xs)))))"
    ))
    .unwrap();
    for name in ["rev/twice", "rev-id"] {
        assert_eq!(
            c.note_add(name, "x").unwrap_err().code,
            "notes.unsupported",
            "{name}"
        );
    }
    c.note_add("rev", "the identity, for now").unwrap();
    c.rename(Kind::Term, "rev", "reverse").unwrap();
    assert_eq!(c.notes("reverse").unwrap().len(), 1);
    assert!(c.view("reverse/twice").is_ok());
    assert_eq!(c.all_notes().unwrap().len(), 1);
}

#[test]
fn view_lays_out_a_long_def_and_its_spec() {
    let mut c = cb();
    c.define(
        "(def sum-three : (-> Int Int Int Int) (fn (first-argument second-argument third-argument) \
         (+ first-argument (+ second-argument third-argument)))) \
         (spec sum-three : (-> Int Int Int Int) (prop commutes-in-the-first-two \
         (fn (first-argument second-argument third-argument) \
         (eq (sum-three first-argument second-argument third-argument) \
         (sum-three second-argument first-argument third-argument)))))",
    )
    .unwrap();
    let v = c.view("sum-three").unwrap();
    assert_eq!(
        v.source,
        "(def sum-three : (-> Int Int Int Int)\n  \
         (fn (first-argument second-argument third-argument)\n    \
         (+ first-argument (+ second-argument third-argument))))"
    );
    assert_eq!(
        v.spec.as_deref(),
        Some(
            "(spec sum-three : (-> Int Int Int Int)\n  \
             (prop commutes-in-the-first-two\n    \
             (fn (first-argument second-argument third-argument)\n      \
             (eq (sum-three first-argument second-argument third-argument)\n        \
             (sum-three second-argument first-argument third-argument)))))"
        )
    );
    let stored = c.stored_source(Kind::Term, "sum-three").unwrap().unwrap();
    assert!(!stored.contains('\n'), "{stored}");
    assert_eq!(
        stored,
        "(def sum-three : (-> Int Int Int Int) \
         (fn (first-argument second-argument third-argument) \
         (+ first-argument (+ second-argument third-argument))))"
    );
    let row = c
        .stored_source(Kind::Spec, "sum-three/commutes-in-the-first-two")
        .unwrap()
        .unwrap();
    assert_eq!(
        row,
        "(spec sum-three : (-> Int Int Int Int) (prop commutes-in-the-first-two \
         (fn (first-argument second-argument third-argument) \
         (eq (sum-three first-argument second-argument third-argument) \
         (sum-three second-argument first-argument third-argument)))))"
    );
}
