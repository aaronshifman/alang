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
