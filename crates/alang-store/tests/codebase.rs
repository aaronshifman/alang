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

fn moved_names(u: &Updated) -> Vec<String> {
    let mut v: Vec<String> = u.moved.iter().map(|m| m.name.clone()).collect();
    v.sort();
    v
}

#[test]
fn updates_with_the_same_type_propagate() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (+ one 1))").unwrap();
    let old_two = c.view("two").unwrap().item.hash;
    let u = c.update("one", "(def one 5)").unwrap();
    assert_eq!(moved_names(&u), ["one", "two"]);
    assert!(u.todo.is_empty());
    assert_ne!(c.view("two").unwrap().item.hash, old_two);
    assert_eq!(c.history("one").unwrap().len(), 2);
}

#[test]
fn dependents_that_no_longer_check_go_to_todo() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (+ one 1))").unwrap();
    let old_two = c.view("two").unwrap().item.hash;
    let u = c.update("one", "(def one \"s\")").unwrap();
    assert_eq!(moved_names(&u), ["one"]);
    assert_eq!(u.todo.len(), 1);
    assert_eq!(u.todo[0].name, "two");
    assert!(
        u.todo[0].reason.starts_with("type.mismatch"),
        "{}",
        u.todo[0].reason
    );
    assert_eq!(
        c.view("two").unwrap().item.hash,
        old_two,
        "two keeps the old version"
    );
    assert_eq!(c.todo().unwrap().len(), 1);
    c.update("two", "(def two (string-append one \"!\"))")
        .unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn data_updates_recheck_their_users() {
    let mut c = cb();
    c.define(
        "(data Color (Red) (Green))\n\
         (def name-of (fn (c) (match c ((Red) \"r\") ((Green) \"g\"))))\n\
         (def red (Red))",
    )
    .unwrap();
    let u = c
        .update("Color", "(data Color (Red) (Green) (Blue))")
        .unwrap();
    assert_eq!(moved_names(&u), ["Color", "red"]);
    assert_eq!(u.todo.len(), 1);
    assert_eq!(u.todo[0].name, "name-of");
    assert!(
        u.todo[0].reason.starts_with("type.non_exhaustive"),
        "{}",
        u.todo[0].reason
    );
    // name-of still refers to the old Color, now shown by hash.
    let t = c.view("name-of").unwrap().item.type_text;
    assert!(
        t.starts_with("(-> Color#") && t.ends_with(" String)"),
        "{t}"
    );
}

#[test]
fn updating_one_member_of_a_recursive_group_rechecks_the_group() {
    let mut c = cb();
    c.define(
        "(def even? (fn (n) (if (eq n 0) true (odd? (- n 1)))))\n\
         (def odd? (fn (n) (if (eq n 0) false (even? (- n 1)))))",
    )
    .unwrap();
    let old = c.view("even?").unwrap().item.hash;
    let u = c
        .update(
            "even?",
            "(def even? (fn (n) (if (eq n 0) true (if (eq n 1) false (odd? (- n 1))))))",
        )
        .unwrap();
    assert_eq!(moved_names(&u), ["even?", "odd?"]);
    let e = c.view("even?").unwrap().item.hash;
    assert_ne!(e, old);
    assert_eq!(e, c.view("odd?").unwrap().item.hash, "still one group");
}

#[test]
fn update_errors() {
    let mut c = cb();
    c.define("(def one 1)").unwrap();
    assert_eq!(
        code(c.update("one", "(def one 1)\n(def two 2)")),
        "store.update_one_form"
    );
    assert_eq!(
        code(c.update("one", "(def uno 1)")),
        "store.update_mismatch"
    );
    assert_eq!(code(c.update("zero", "(def zero 0)")), "store.not_found");
    assert_eq!(
        code(c.update("one", "(def one (+ 1 true))")),
        "type.mismatch"
    );
    assert_eq!(
        c.history("one").unwrap().len(),
        1,
        "a failed update changes nothing"
    );
}

#[test]
fn updating_one_alias_leaves_the_others_alone() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g 1)").unwrap();
    c.define("(def h (+ g 1))").unwrap();
    let old = c.view("g").unwrap().item.hash;
    let old_h = c.view("h").unwrap().item.hash;
    let u = c.update("f", "(def f 2)").unwrap();
    assert_eq!(moved_names(&u), ["f"]);
    assert!(u.todo.is_empty());
    assert_ne!(c.view("f").unwrap().item.hash, old);
    let g = c.view("g").unwrap();
    assert_eq!((g.item.hash, g.source.as_str()), (old, "(def g 1)"));
    assert_eq!(c.view("h").unwrap().item.hash, old_h);
    assert_eq!(c.history("g").unwrap().len(), 1);
    assert_eq!(c.history("h").unwrap().len(), 1);
}

fn dependency_names(c: &Codebase, name: &str) -> Vec<String> {
    c.dependencies(name)
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect()
}

/// a moves; b and c use a, and c also uses b. Whichever of b and c is re-checked first, c must
/// end up on the new b. Several variants vary the hashes, and so the order of the re-checks.
#[test]
fn diamonds_end_on_the_newest_versions() {
    let mut twice = false;
    for k in 0..6 {
        let mut c = cb();
        c.define(&format!(
            "(def a 1)\n(def b (+ a {k}))\n(def c (+ a b))\n(def d (+ c 1))"
        ))
        .unwrap();
        let u = c.update("a", "(def a 5)").unwrap();
        twice |= u.moved.iter().filter(|m| m.name == "c").count() > 1;
        assert!(u.todo.is_empty(), "{k}: {:?}", u.todo);
        assert!(c.todo().unwrap().is_empty());
        let mut names = moved_names(&u);
        names.dedup();
        assert_eq!(names, ["a", "b", "c", "d"], "{k}");
        assert_eq!(
            dependency_names(&c, "c"),
            ["a", "b"],
            "{k}: c uses the new a and b"
        );
        assert_eq!(dependency_names(&c, "d"), ["c"], "{k}: d uses the newest c");
    }
    assert!(twice, "some variant re-checks c before b");
}

/// The same diamond with data types, so that a dependent's *type* mentions a member that moves
/// twice (C: old -> mid -> new). That must not be mistaken for a type change.
#[test]
fn members_that_move_twice_do_not_change_their_users_types() {
    let mut twice = false;
    for k in 0..8 {
        let ints = " Int".repeat(k);
        let mut c = cb();
        c.define(&format!(
            "(data A (A1))\n(data B (B1 A))\n(data C (C1 A B{ints}))\n\
             (def use-c (fn (x) (match x ((C1 _ _{}) 0))))\n\
             (data D (D1 C))",
            " _".repeat(k)
        ))
        .unwrap();
        let u = c.update("A", "(data A (A1) (A2))").unwrap();
        assert!(u.todo.is_empty(), "{k}: {:?}", u.todo);
        twice |= u.moved.iter().filter(|m| m.name == "C").count() > 1;
        let mut names = moved_names(&u);
        names.dedup();
        assert_eq!(names, ["A", "B", "C", "D", "use-c"], "{k}");
        assert_eq!(dependency_names(&c, "C"), ["A", "B"], "{k}");
        assert_eq!(dependency_names(&c, "use-c"), ["C"], "{k}");
        assert_eq!(dependency_names(&c, "D"), ["C"], "{k}");
    }
    assert!(twice, "some variant re-checks C before B");
}
