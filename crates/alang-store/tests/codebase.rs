#![allow(clippy::result_large_err)]

use alang_store::*;
use alang_syntax::parse_expr;
use alang_types::{check_expr, type_text};

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))";
const LENGTH: &str = "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

fn cb() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

fn code<T: std::fmt::Debug>(r: Result<T, Vec<alang_syntax::Diagnostic>>) -> String {
    r.unwrap_err()[0].code.clone()
}

#[test]
fn define_stores_and_views() {
    let mut c = cb();
    let d = c.define(&format!("{LIST}\n{LENGTH}")).unwrap();
    let got: Vec<(Kind, &str, &str)> = d
        .items
        .iter()
        .map(|i| (i.kind, i.name.as_str(), i.type_text.as_str()))
        .collect();
    assert_eq!(
        got,
        vec![
            (Kind::Data, "List", "(List a)"),
            (Kind::Term, "length", "(forall (a) (-> (List a) Int))")
        ]
    );
    let v = c.view("length").unwrap();
    assert_eq!(v.item.type_text, "(forall (a) (-> (List a) Int))");
    assert_eq!(v.source, LENGTH);
    assert_eq!(v.item.hash, d.items[1].hash);
    let t = c.view("List").unwrap();
    assert_eq!((t.item.kind, t.source.as_str()), (Kind::Data, LIST));
    assert_eq!(code(c.view("nope").map_err(|d| vec![d])), "store.not_found");
}

#[test]
fn listing_dependencies_and_history() {
    let mut c = cb();
    c.define(&format!("{LIST}\n{LENGTH}")).unwrap();
    let names: Vec<String> = c.ls("").unwrap().into_iter().map(|i| i.name).collect();
    assert_eq!(names, ["List", "length"]);
    assert_eq!(c.ls("le").unwrap().len(), 1);
    let deps: Vec<String> = c
        .dependencies("length")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(deps, ["List"]);
    let users: Vec<String> = c
        .dependents("List")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(users, ["length"]);
    let h = c.history("length").unwrap();
    assert_eq!(
        (h.len(), h[0].old, h[0].cause.as_str()),
        (1, None, "define")
    );
}

#[test]
fn define_rejects_existing_names_and_bad_programs() {
    let mut c = cb();
    c.define(
        LENGTH
            .replace("(match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))", "0")
            .as_str(),
    )
    .unwrap();
    assert_eq!(code(c.define("(def length 1)")), "store.name_exists");
    assert_eq!(code(c.define("(def bad (+ 1 true))")), "type.mismatch");
    assert!(c.ls("bad").unwrap().is_empty());
    assert_eq!(code(c.define("(def")), "parse.unexpected_eof");
}

#[test]
fn later_definitions_build_on_earlier_ones() {
    let mut c = cb();
    c.define("(def two (+ 1 1))").unwrap();
    c.define("(def four (+ two two))").unwrap();
    let deps: Vec<String> = c
        .dependencies("four")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(deps, ["two"]);
    let env = c.env().unwrap();
    let checked = check_expr(&env, &parse_expr("(+ four 1)").unwrap()).unwrap();
    assert_eq!(type_text(&checked.scheme.to_surface()), "Int");
}

#[test]
fn codebases_persist_on_disk() {
    let path =
        std::env::temp_dir().join(format!("alang-test-{}-persist.alang", std::process::id()));
    let _ = std::fs::remove_file(&path);
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define(&format!("{LIST}\n{LENGTH}")).unwrap();
    }
    let c = Codebase::open(&path).unwrap();
    assert_eq!(
        c.view("length").unwrap().item.type_text,
        "(forall (a) (-> (List a) Int))"
    );
    std::fs::remove_file(&path).unwrap();
}

#[test]
fn aliases_keep_their_own_source() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g 1)").unwrap();
    let (f, g) = (c.view("f").unwrap(), c.view("g").unwrap());
    assert_eq!(f.source, "(def f 1)");
    assert_eq!(g.source, "(def g 1)");
    assert_eq!(f.item.hash, g.item.hash);
    assert_eq!(c.view("g").unwrap().item.name, "g");
}

#[test]
fn dependencies_list_every_alias_of_a_member() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g 1)").unwrap();
    c.define("(def h (+ g 1))").unwrap();
    let deps: Vec<String> = c
        .dependencies("h")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(deps, ["f", "g"]);
}

#[test]
fn first_order_survives_across_defines() {
    let mut c = cb();
    c.define("(data Fun (Wrap (-> Int Int)))").unwrap();
    assert_eq!(
        code(c.define("(def bad (eq (Wrap (fn (x) x)) (Wrap (fn (x) x))))")),
        "type.not_first_order"
    );
}
