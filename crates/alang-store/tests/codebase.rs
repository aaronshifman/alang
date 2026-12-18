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
    let dir = tempfile::Builder::new()
        .prefix("alang-test-persist-")
        .tempdir()
        .unwrap();
    let path = dir.path().join("c.alang");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define(&format!("{LIST}\n{LENGTH}")).unwrap();
    }
    let c = Codebase::open(&path).unwrap();
    assert_eq!(
        c.view("length").unwrap().item.type_text,
        "(forall (a) (-> (List a) Int))"
    );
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

/// Reverting an update makes the dependents it broke current again: they still point at the
/// version that is back, so they check and leave todo without moving.
#[test]
fn reverting_an_update_clears_the_todo_it_made() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (+ one 1))\n(def three (+ two 1))")
        .unwrap();
    let old_two = c.view("two").unwrap().item.hash;
    let u = c.update("one", "(def one \"s\")").unwrap();
    assert_eq!(u.todo.len(), 1);
    assert_eq!(c.todo().unwrap().len(), 1);
    let u = c.update("one", "(def one 1)").unwrap();
    assert_eq!(moved_names(&u), ["one"]);
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    assert!(c.todo().unwrap().is_empty());
    assert_eq!(c.view("two").unwrap().item.hash, old_two);
    assert_eq!(c.history("two").unwrap().len(), 1, "two never moved");
}

/// A dependent in todo for another reason stays there (with a fresh reason) when one of its
/// dependencies is reverted.
#[test]
fn a_revert_leaves_other_breakage_in_todo() {
    let mut c = cb();
    c.define("(def one 1)\n(def uno 1)\n(def two (+ one uno))")
        .unwrap();
    c.update("one", "(def one \"s\")").unwrap();
    c.update("uno", "(def uno \"s\")").unwrap();
    let u = c.update("one", "(def one 1)").unwrap();
    assert_eq!(u.todo.len(), 1);
    assert_eq!(u.todo[0].name, "two");
    assert!(
        u.todo[0].reason.starts_with("type.mismatch"),
        "{}",
        u.todo[0].reason
    );
    assert_eq!(c.todo().unwrap().len(), 1);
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
        let old_c = c.view("c").unwrap().item.hash;
        let u = c.update("a", "(def a 5)").unwrap();
        twice |= c.history("c").unwrap().len() > 2;
        let mc: Vec<&Moved> = u.moved.iter().filter(|m| m.name == "c").collect();
        assert_eq!(mc.len(), 1, "{k}: one moved entry per name");
        assert_eq!(mc[0].old.map(|o| o.hash), Some(old_c), "{k}");
        assert_eq!(mc[0].new.hash, c.view("c").unwrap().item.hash, "{k}");
        assert!(u.todo.is_empty(), "{k}: {:?}", u.todo);
        assert!(c.todo().unwrap().is_empty());
        assert_eq!(moved_names(&u), ["a", "b", "c", "d"], "{k}");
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
    for k in 0..32 {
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
        twice |= c.history("C").unwrap().len() > 2;
        assert_eq!(moved_names(&u), ["A", "B", "C", "D", "use-c"], "{k}");
        assert_eq!(dependency_names(&c, "C"), ["A", "B"], "{k}");
        assert_eq!(dependency_names(&c, "use-c"), ["C"], "{k}");
        assert_eq!(dependency_names(&c, "D"), ["C"], "{k}");
    }
    assert!(twice, "some variant re-checks C before B");
}

/// An update that makes f use g, where g already uses f, closes a cycle: g is absorbed into one
/// recursive group with the new f.
#[test]
fn updates_that_close_a_cycle_absorb_it() {
    let mut c = cb();
    c.define("(def f 1)\n(def g (+ f 1))").unwrap();
    let u = c.update("f", "(def f (if (eq g 0) 1 2))").unwrap();
    assert_eq!(moved_names(&u), ["f", "g"]);
    assert!(u.todo.is_empty());
    assert!(c.todo().unwrap().is_empty());
    let (f, g) = (c.view("f").unwrap(), c.view("g").unwrap());
    assert_eq!(f.item.hash, g.item.hash, "one group");
    assert_eq!(g.source, "(def g (+ f 1))");
}

#[test]
fn a_cycle_whose_absorbed_forms_fail_changes_nothing() {
    let mut c = cb();
    c.define("(def f 1)\n(def g (+ f 1))").unwrap();
    let before = c.ls("").unwrap();
    assert_eq!(
        code(c.update("f", "(def f (if (eq g 0) \"a\" \"b\"))")),
        "type.mismatch"
    );
    assert_eq!(c.ls("").unwrap(), before);
    assert!(c.todo().unwrap().is_empty());
    assert_eq!(c.history("f").unwrap().len(), 1);
    assert_eq!(c.history("g").unwrap().len(), 1);
}

/// If c is re-checked before mk, it fails (the new A1 against mk's old A); it must be re-checked
/// again once mk moves, and so must not stay in todo.
#[test]
fn rechecks_are_repeated_when_more_dependencies_move() {
    for k in 0..8 {
        let mut c = cb();
        c.define(&format!(
            "(data A (A1))\n(def mk (fn (n) (A1)))\n\
             (def c (fn (y) (if (eq y {k}) (A1) (mk y))))"
        ))
        .unwrap();
        let u = c.update("A", "(data A (A1) (A2))").unwrap();
        assert!(u.todo.is_empty(), "{k}: {:?}", u.todo);
        assert!(c.todo().unwrap().is_empty(), "{k}");
        assert_eq!(dependency_names(&c, "c"), ["A", "mk"], "{k}");
    }
}

/// x uses the untouched alias g and k; if x is re-checked before k moves it is a no-op, and it
/// must be re-checked again once k moves.
#[test]
fn dependents_are_not_left_on_stale_versions() {
    for j in 1..10 {
        let mut c = cb();
        c.define("(def f 1)").unwrap();
        c.define("(def g 1)").unwrap();
        c.define(&format!("(def k (+ f {j}))\n(def x (+ g k))"))
            .unwrap();
        let u = c.update("f", "(def f 2)").unwrap();
        assert!(u.todo.is_empty(), "{j}: {:?}", u.todo);
        assert!(c.todo().unwrap().is_empty(), "{j}");
        let deps = dependency_names(&c, "x");
        assert!(deps.iter().all(|d| !d.contains('#')), "{j}: {deps:?}");
        assert_eq!(deps, ["g", "k"], "{j}");
    }
}

/// s and f are aliases, so g (in todo after s changes) still reaches f's member through s. Making
/// f use g absorbs g, which no longer checks; the error says why g was re-checked.
#[test]
fn absorbed_failures_explain_the_recheck() {
    let mut c = cb();
    c.define("(def s 1)").unwrap();
    c.define("(def f 1)").unwrap();
    c.define("(def g (+ f s))").unwrap();
    let u = c.update("s", "(def s \"x\")").unwrap();
    assert_eq!(u.todo.len(), 1);
    assert_eq!(u.todo[0].name, "g");
    let ds = c.update("f", "(def f (if (eq g 0) 1 2))").unwrap_err();
    let d = ds
        .iter()
        .find(|d| {
            d.path
                .as_deref()
                .is_some_and(|p| p == "g" || p.starts_with("g/"))
        })
        .unwrap_or_else(|| panic!("no diagnostic rooted at g: {ds:?}"));
    assert!(
        d.hint.as_deref().is_some_and(|h| h.contains(
            "`g` was re-checked with `f` because the update makes them mutually recursive"
        )),
        "{d:?}"
    );
}

#[test]
fn renaming_a_definition_rewrites_its_users() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (+ one 1))").unwrap();
    let h = c.view("one").unwrap().item.hash;
    c.rename(Kind::Term, "one", "uno").unwrap();
    assert_eq!(code(c.view("one").map_err(|d| vec![d])), "store.not_found");
    assert_eq!(c.view("uno").unwrap().item.hash, h, "renaming keeps hashes");
    assert_eq!(c.view("two").unwrap().source, "(def two (+ uno 1))");
    let u = c.update("uno", "(def uno 7)").unwrap();
    assert_eq!(moved_names(&u), ["two", "uno"]);
}

#[test]
fn renaming_a_type_rewrites_annotations() {
    let mut c = cb();
    c.define(&format!(
        "{LIST}\n(def lens : (forall (a) (-> (List a) Int)) (fn (xs) 0))"
    ))
    .unwrap();
    c.rename(Kind::Data, "List", "Seq").unwrap();
    assert_eq!(
        c.view("lens").unwrap().item.type_text,
        "(forall (a) (-> (Seq a) Int))"
    );
    assert_eq!(
        c.view("lens").unwrap().source,
        "(def lens : (forall (a) (-> (Seq a) Int)) (fn (xs) 0))"
    );
    assert_eq!(
        c.view("Seq").unwrap().source,
        "(data (Seq a) (Nil) (Cons a (Seq a)))"
    );
}

#[test]
fn rename_errors() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (fn (x) (+ one x)))")
        .unwrap();
    let e = c.rename(Kind::Term, "one", "x").unwrap_err();
    assert_eq!(e[0].code, "store.rename_capture");
    assert_eq!(e[0].path.as_deref(), Some("two"));
    assert!(c.view("one").is_ok(), "a refused rename changes nothing");
    assert_eq!(
        code(c.rename(Kind::Term, "one", "Uno")),
        "store.invalid_name"
    );
    assert_eq!(code(c.rename(Kind::Term, "one", "+")), "store.invalid_name");
    assert_eq!(
        code(c.rename(Kind::Term, "one", "two")),
        "store.name_exists"
    );
    assert_eq!(code(c.rename(Kind::Term, "zero", "nil")), "store.not_found");
}

#[test]
fn renaming_one_alias_leaves_the_others_alone() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g 1)").unwrap();
    c.rename(Kind::Term, "f", "k").unwrap();
    assert_eq!(c.view("g").unwrap().source, "(def g 1)");
    assert_eq!(c.view("k").unwrap().source, "(def k 1)");
    let h = c.history("k").unwrap();
    assert_eq!(h.last().unwrap().cause, "rename from f");
    assert_eq!(c.history("f").unwrap().last().unwrap().cause, "rename to k");
}

#[test]
fn renaming_rewrites_names_in_todo() {
    let mut c = cb();
    c.define("(def f 1)\n(def g (+ f 1))").unwrap();
    let u = c.update("f", "(def f \"s\")").unwrap();
    assert_eq!(u.todo.len(), 1);
    c.rename(Kind::Term, "f", "k").unwrap();
    assert_eq!(c.view("g").unwrap().source, "(def g (+ k 1))");
    let src = c.view("g").unwrap().source;
    let u = c.update("k", "(def k 2)").unwrap();
    assert_eq!(moved_names(&u), ["k"]);
    assert_eq!(c.todo().unwrap().len(), 1);
    assert_eq!(c.todo().unwrap()[0].name, "g");
    c.update("g", &src).unwrap();
    assert!(c.todo().unwrap().is_empty());
    assert_eq!(dependency_names(&c, "g"), ["k"]);
}

#[test]
fn match_pattern_binders_capture_renamed_terms() {
    let mut c = cb();
    c.define(&format!(
        "{LIST}\n(def one 1)\n(def m (fn (xs) (match xs ((Nil) one) ((Cons x _) (+ x one)))))"
    ))
    .unwrap();
    assert_eq!(
        code(c.rename(Kind::Term, "one", "x")),
        "store.rename_capture"
    );
    assert!(c.view("one").is_ok());

    let mut c = cb();
    c.define("(def one 1)\n(def inc (fn (x) (+ x 1)))\n(def two (+ one 1))")
        .unwrap();
    c.rename(Kind::Term, "one", "x").unwrap();
    assert_eq!(c.view("inc").unwrap().source, "(def inc (fn (x) (+ x 1)))");
    assert_eq!(c.view("two").unwrap().source, "(def two (+ x 1))");
}

#[test]
fn a_rename_refused_partway_changes_nothing() {
    let mut c = cb();
    // `a` is rewritten before `z` (name order), and `z` captures.
    c.define("(def one 1)\n(def a (+ one 1))\n(def z (fn (x) (+ x one)))")
        .unwrap();
    let snapshot = |c: &Codebase| {
        let items = c.ls("").unwrap();
        let sources: Vec<String> = items
            .iter()
            .map(|i| c.view(&i.name).unwrap().source)
            .collect();
        let history: Vec<_> = ["one", "a", "z", "x"]
            .iter()
            .map(|n| c.history(n).unwrap())
            .collect();
        (items, sources, history, c.todo().unwrap())
    };
    let before = snapshot(&c);
    assert_eq!(
        code(c.rename(Kind::Term, "one", "x")),
        "store.rename_capture"
    );
    assert_eq!(snapshot(&c), before);
    assert_eq!(c.view("a").unwrap().source, "(def a (+ one 1))");
}

#[test]
fn renaming_a_name_in_todo_moves_its_entry() {
    let mut c = cb();
    c.define("(def f 1)\n(def g (+ f 1))").unwrap();
    c.update("f", "(def f \"s\")").unwrap();
    let reason = c.todo().unwrap()[0].reason.clone();
    c.rename(Kind::Term, "g", "h").unwrap();
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!(
        (todo[0].name.as_str(), todo[0].reason.as_str()),
        ("h", reason.as_str())
    );
    assert_eq!(c.view("h").unwrap().source, "(def h (+ f 1))");
    c.update("h", "(def h (string-append f \"!\"))").unwrap();
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn find_searches_by_type() {
    let mut c = cb();
    c.define(&format!(
        "{LIST}\n{LENGTH}\n(def inc (fn (n) (+ n 1)))\n\
         (def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))"
    ))
    .unwrap();
    let names =
        |p: &str| -> Vec<String> { c.find(p).unwrap().into_iter().map(|i| i.name).collect() };
    assert_eq!(names("(-> (List a) Int)"), ["length"]);
    assert_eq!(names("(-> (List Int) Int)"), ["length"]);
    assert_eq!(names("(-> Int Int)"), ["inc"]);
    assert!(names("(-> a a)").is_empty());
    assert_eq!(names("(-> (-> Int Bool) (List Int) (List Bool))"), ["map"]);
    assert_eq!(code(c.find("(-> Strng Int)")), "resolve.unknown_type");
}

#[test]
fn find_accepts_top_level_forall() {
    let mut c = cb();
    c.define(&format!("{LIST}\n{LENGTH}")).unwrap();
    let names =
        |p: &str| -> Vec<String> { c.find(p).unwrap().into_iter().map(|i| i.name).collect() };
    assert_eq!(names("(forall (a) (-> (List a) Int))"), ["length"]);
    assert_eq!(
        names("(forall (a) (-> (List a) Int))"),
        names("(-> (List a) Int)")
    );
    assert_eq!(
        code(c.find("(-> (forall (a) (List a)) Int)")),
        "type.higher_rank"
    );
}

/// DX1 §3: a pattern's type names resolve as `define`'s do (a unique suffix, no `use`).
#[test]
fn find_resolves_short_type_names_as_define_does() {
    let mut c = cb();
    c.define(
        "(namespace geo)\n(data Shape (Circle Float))\n\
         (def area (fn (s) (match s ((Circle r) (*. r r)))))",
    )
    .unwrap();
    let names = |c: &Codebase, p: &str| -> Vec<String> {
        c.find(p).unwrap().into_iter().map(|i| i.name).collect()
    };
    assert_eq!(names(&c, "(-> Shape Float)"), ["geo.area"]);
    assert_eq!(names(&c, "(-> geo.Shape Float)"), ["geo.area"]);
    c.define("(namespace art)\n(data Shape (Blob))").unwrap();
    assert_eq!(code(c.find("(-> Shape Float)")), "resolve.ambiguous");
}

/// DX1 §3: inside `namespace`, a pattern resolves as `define` there does, so the namespace's
/// internal types resolve, in full or by a unique suffix.
#[test]
fn find_in_a_namespace_resolves_its_internal_types() {
    let mut c = cb();
    c.define("(namespace geo.internal)\n(data Hid (MkHid Int))")
        .unwrap();
    c.define("(namespace geo)\n(def hide (fn (n) (internal.MkHid n)))")
        .unwrap();
    let l = Listing {
        prefix: String::new(),
        namespace: Some("geo".into()),
        include_libs: false,
        internal: false,
    };
    let names = |p: &str| -> Vec<String> {
        c.find_in(p, &l)
            .unwrap()
            .0
            .into_iter()
            .map(|i| i.name)
            .collect()
    };
    assert_eq!(names("(-> Int geo.internal.Hid)"), ["geo.hide"]);
    assert_eq!(names("(-> Int Hid)"), ["geo.hide"]);
    // Outside geo the internal type stays private, as in `define`.
    assert_eq!(code(c.find("(-> Int geo.internal.Hid)")), "resolve.private");
}

/// DX1 §3: builtins are found by type and by name, beside the stored definitions.
#[test]
fn find_lists_matching_builtins() {
    let c = cb();
    let (items, builtins) = c.find_typed("(-> String String String)").unwrap();
    assert!(items.is_empty(), "{items:?}");
    let b = builtins
        .iter()
        .find(|b| b.name == "string-append")
        .unwrap_or_else(|| panic!("{builtins:?}"));
    assert!(b.type_text.starts_with("(-> String String"), "{b:?}");
    let named: Vec<String> = c
        .builtins_named("catch")
        .unwrap()
        .into_iter()
        .map(|b| b.name)
        .collect();
    assert_eq!(named, ["catch-fault"]);
}

#[test]
fn find_reports_every_alias_and_respects_first_order() {
    let mut c = cb();
    c.define("(def f 1)\n(def id (fn (x) x))\n(def sh (fn (x) (show x)))")
        .unwrap();
    c.define("(def g 1)").unwrap();
    let names =
        |p: &str| -> Vec<String> { c.find(p).unwrap().into_iter().map(|i| i.name).collect() };
    assert_eq!(names("Int"), ["f", "g"]);
    assert_eq!(names("(-> a a)"), ["id"]);
    assert!(names("(-> (-> Int Int) String)").is_empty());
    assert_eq!(names("(-> Int String)"), ["sh"]);
    assert_eq!(names("(-> a String)"), ["sh"]);
}

#[test]
fn find_matches_old_types_by_their_hash_names() {
    let mut c = cb();
    c.define(
        "(data Color (Red) (Green))\n\
         (def name-of (fn (c) (match c ((Red) \"r\") ((Green) \"g\"))))",
    )
    .unwrap();
    c.update("Color", "(data Color (Red) (Green) (Blue))")
        .unwrap();
    let t = c.view("name-of").unwrap().item.type_text;
    let old = t
        .strip_prefix("(-> ")
        .and_then(|r| r.strip_suffix(" String)"))
        .unwrap()
        .to_string();
    assert!(old.starts_with("Color#"), "{old}");
    let names =
        |p: &str| -> Vec<String> { c.find(p).unwrap().into_iter().map(|i| i.name).collect() };
    assert_eq!(names(&format!("(-> {old} String)")), ["name-of"]);
    assert!(names("(-> Color String)").is_empty());
}

#[test]
fn rename_rejects_the_display_name_separator() {
    let mut c = cb();
    c.define(
        "(data Color (Red) (Green))\n\
         (def name-of (fn (c) (match c ((Red) \"r\") ((Green) \"g\"))))",
    )
    .unwrap();
    c.update("Color", "(data Color (Red) (Green) (Blue))")
        .unwrap();
    let e = c.rename(Kind::Data, "Color", "Color#205ecb3f").unwrap_err();
    assert_eq!(e[0].code, "store.invalid_name");
    assert!(e[0].hint.as_deref().unwrap().contains('#'));
    assert!(c.view("Color").is_ok());
}

#[test]
fn define_and_update_reject_hash_in_binders() {
    let mut c = cb();
    let r = c.define("(def a#b 1)");
    assert_eq!(code(r), "store.invalid_name");
    assert_eq!(code(c.define("(data C#x (A))")), "store.invalid_name");
    assert_eq!(code(c.define("(data C (A#x))")), "store.invalid_name");
    assert_eq!(code(c.define("(data C (A#x : C))")), "store.invalid_name");
    c.define("(def a 1)").unwrap();
    assert_eq!(code(c.update("a#b", "(def a#b 2)")), "store.invalid_name");
    assert_eq!(
        code(c.update("a", "(def a 2)\n(def b#c 1)")),
        "store.invalid_name"
    );
    assert_eq!(
        code(c.define("(def a#b 1)\n(def a 1)")),
        "store.invalid_name"
    );
}

#[test]
fn rename_with_the_wrong_kind_says_so() {
    let mut c = cb();
    c.define("(data Color (Red))\n(def one 1)").unwrap();
    let e = c.rename(Kind::Term, "Color", "colour").unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
    assert_eq!(
        e[0].hint.as_deref(),
        Some("`Color` is a data type, not a definition")
    );
    let e = c.rename(Kind::Data, "one", "Uno").unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
    assert_eq!(
        e[0].hint.as_deref(),
        Some("`one` is a definition, not a data type")
    );
}

#[test]
fn old_versions_can_be_looked_up_by_display_name_or_hash() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g (+ f 1))").unwrap();
    let old_g = c.view("g").unwrap().item;
    let old_f = c.view("f").unwrap().item;
    c.update("f", "(def f 2)").unwrap();
    // The old `g` is reachable by its full hash, and its dependency is the old `f`.
    let deps = c.dependencies(&old_g.hash.to_string()).unwrap();
    assert_eq!(deps.len(), 1, "{deps:?}");
    let f_name = &deps[0].name;
    assert_eq!(f_name, &format!("f#{}", old_f.hash.short()));
    // Its display name views the source it was stored with.
    let v = c.view(f_name).unwrap();
    assert_eq!(v.source, "(def f 1)");
    assert_eq!(&v.item.name, f_name);
    assert_eq!(v.item.hash, old_f.hash);
    // So does its full hash, alone or with a member index.
    let full = old_f.hash.to_string();
    assert_eq!(c.view(&full).unwrap().source, "(def f 1)");
    assert_eq!(c.view(&format!("{full}:0")).unwrap().source, "(def f 1)");
    assert_eq!(c.dependents(f_name).unwrap().len(), 1);
    // The current `f` is unaffected.
    assert_eq!(c.view("f").unwrap().source, "(def f 2)");
    // A prefix that matches nothing is not found; one that matches several is ambiguous.
    let new_f = c.view("f").unwrap().item.hash.to_string();
    let none = "0123456789abcdef"
        .chars()
        .find(|d| !full.starts_with(*d) && !new_f.starts_with(*d))
        .unwrap();
    assert_eq!(
        code(c.view(&format!("f#{none}")).map_err(|d| vec![d])),
        "store.not_found"
    );
    assert_eq!(
        code(c.view("nope#0").map_err(|d| vec![d])),
        "store.not_found"
    );
    let d = c.view("f#").unwrap_err();
    assert_eq!(d.code, "store.ambiguous");
    // Each candidate is listed by its short hash, as results print it (A1 T9).
    let old_short = c.short_hash(&old_f.hash).unwrap();
    assert!(d.message.contains(&format!("{old_short} (f#")), "{d:?}");
    assert!(!d.message.contains(&full), "no full hash: {d:?}");
    assert_eq!(
        code(c.view(&format!("{full}:5")).map_err(|d| vec![d])),
        "store.not_found"
    );
}

/// Runs `f` on its own thread and fails if it takes longer than `secs` seconds.
fn within<T: Send + 'static>(secs: u64, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(f());
    });
    rx.recv_timeout(std::time::Duration::from_secs(secs))
        .expect("did not finish in time")
}

/// The shared setup of the stale-cycle repros. Afterwards, with members numbered in order:
/// - `y` is y3 = `(+ g 0)`, which uses g1;
/// - `g` is g1 = `(+ y z)`, in todo, and uses y1 and z1;
/// - `z` is z2 = `"s"`.
///
/// So y3 -> g1 -> y1 is not a cycle of hashes, but `g`'s re-check against the current `y` would
/// make the new g use y3, which uses g1, g's own previous version.
fn stale_cycle() -> Codebase {
    let mut c = cb();
    c.define("(def y 1)\n(def z 7)\n(def g (+ y z))").unwrap();
    let u = c.update("y", "(def y \"s\")").unwrap();
    assert_eq!(u.todo.len(), 1, "g breaks");
    let u = c.update("y", "(def y (+ g 0))").unwrap();
    assert_eq!(moved_names(&u), ["y"]);
    let u = c.update("z", "(def z \"s\")").unwrap();
    assert_eq!(moved_names(&u), ["z"]);
    c
}

/// Reverting z to `(def z 7)` makes z1 current again, so g (in todo, using z1) is re-checked: the
/// new g would be `(+ y3 z1)`, and y3 uses g1, g's current version. Moving g would close a cycle
/// through stale versions (g2 -> y3 -> g1), so g stays on g1 and its todo reason says why. Before
/// the fix this looped forever: g -> g2, y -> y4, g -> g3, ...
#[test]
fn a_revert_does_not_close_a_cycle_through_old_versions() {
    let (u, c) = within(20, || {
        let mut c = stale_cycle();
        let g = c.view("g").unwrap().item.hash;
        let y = c.view("y").unwrap().item.hash;
        let u = c.update("z", "(def z 7)").unwrap();
        assert_eq!(c.view("g").unwrap().item.hash, g, "g did not move");
        assert_eq!(c.view("y").unwrap().item.hash, y, "y did not move");
        (u, c)
    });
    assert_eq!(moved_names(&u), ["z"]);
    assert_eq!(u.todo.len(), 1, "{:?}", u.todo);
    assert_eq!(u.todo[0].name, "g");
    assert_eq!(
        u.todo[0].reason,
        "updating it would make it depend on its own previous version (a cycle through `y`)"
    );
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!(todo[0].reason, u.todo[0].reason);
    assert_eq!(c.history("g").unwrap().len(), 1);
    assert_eq!(c.history("y").unwrap().len(), 3);
}

/// Updating z to a new value instead: no member uses z2, so nothing is re-checked; g stays in
/// todo on g1 with the reason it got when z became a string, and y stays on y3.
#[test]
fn an_update_after_a_stale_cycle_terminates() {
    let (u, c) = within(20, || {
        let mut c = stale_cycle();
        let g = c.view("g").unwrap().item.hash;
        let y = c.view("y").unwrap().item.hash;
        let u = c.update("z", "(def z 8)").unwrap();
        assert_eq!(c.view("g").unwrap().item.hash, g, "g did not move");
        assert_eq!(c.view("y").unwrap().item.hash, y, "y did not move");
        (u, c)
    });
    assert_eq!(moved_names(&u), ["z"]);
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    let todo = c.todo().unwrap();
    assert_eq!(todo.len(), 1);
    assert_eq!(todo[0].name, "g");
    assert!(todo[0].reason.starts_with("type."), "{}", todo[0].reason);
}

/// Source nesting is bounded by the parser, but inferred types are not: `deep` applies a 64-deep
/// `box64` 65 times, so its type nests `Box` 4,160 deep, past what the decoder reads back. Such a
/// group must never be stored, or every later load of the codebase would fail.
#[test]
fn groups_the_decoder_would_reject_are_not_stored() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            let mut c = cb();
            let boxes = format!("{}x{}", "(Box ".repeat(64), ")".repeat(64));
            c.define(&format!(
                "(data (Box a) (Box a))\n(def box64 (fn (x) {boxes}))"
            ))
            .unwrap();
            let before = c.ls("").unwrap();
            let calls = format!("{}x{}", "(box64 ".repeat(65), ")".repeat(65));
            let ds = c
                .define(&format!("(def deep (fn (x) {calls}))"))
                .unwrap_err();
            assert_eq!(ds[0].code, "store.too_deep", "{ds:?}");
            assert_eq!(c.ls("").unwrap(), before);
            c.env().unwrap();
            // The same goes for an update.
            c.define("(def shallow (fn (x) x))").unwrap();
            let before = c.ls("").unwrap();
            let ds = c
                .update("shallow", &format!("(def shallow (fn (x) {calls}))"))
                .unwrap_err();
            assert_eq!(ds[0].code, "store.too_deep", "{ds:?}");
            assert_eq!(c.ls("").unwrap(), before);
            assert_eq!(c.history("shallow").unwrap().len(), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn non_finite_float_literals_round_trip_through_the_store() {
    let mut c = cb();
    c.define("(def n #nan)\n(def i #inf)\n(def m #-inf)")
        .unwrap();
    for (name, text) in [("n", "#nan"), ("i", "#inf"), ("m", "#-inf")] {
        let v = c.view(name).unwrap();
        assert_eq!(v.source, format!("(def {name} {text})"));
        let mut d = cb();
        d.define(&v.source).unwrap();
        assert_eq!(d.view(name).unwrap().item.hash, v.item.hash, "{name}");
    }
}

#[test]
fn bytes_literals_round_trip_through_the_store() {
    let mut c = cb();
    c.define("(def b #x\"00FF\")\n(def e #x\"\")").unwrap();
    for (name, text) in [("b", "#x\"00ff\""), ("e", "#x\"\"")] {
        let v = c.view(name).unwrap();
        assert_eq!(v.source, format!("(def {name} {text})"));
        let mut d = cb();
        d.define(&v.source).unwrap();
        assert_eq!(d.view(name).unwrap().item.hash, v.item.hash, "{name}");
    }
}

#[test]
fn data_options_are_hashed_and_viewed() {
    let plain = cb().define("(data T (T1 Int))").unwrap().items[0].hash;
    let mut c = cb();
    let src = "(data T (opaque) (T1 Int))";
    let opaque = c.define(src).unwrap().items[0].hash;
    assert_ne!(plain, opaque);
    let v = c.view("T").unwrap();
    assert_eq!(
        (v.item.kind, v.item.hash, v.source.as_str()),
        (Kind::Data, opaque, src)
    );
}

#[test]
fn stored_via_names_are_loaded_under_the_types_namespace() {
    let mut c = cb();
    c.define(
        "(namespace bag)\n(data (L a) (N) (C a (L a)))\n(def bag-of (fn (xs) (Bag xs)))\n\
         (data (Bag a) (opaque) (generate-via bag-of) (Bag (L a)))",
    )
    .unwrap();
    // The stored option names `bag.bag-of`, so a later batch that breaks it is refused.
    let ds = c.update("bag.bag-of", "(def bag-of 5)").unwrap_err();
    assert_eq!(ds[0].code, "type.bad_generate_via", "{ds:?}");
    // The same relative name in another namespace is a different function: `bag.Bag`'s option
    // does not follow it, so updating it to anything is fine.
    c.define("(namespace other)\n(def bag-of 5)").unwrap();
    c.update("other.bag-of", "(def bag-of (fn (n) n))").unwrap();
}

/// A1 T7: `stale_from_names` finds stored todo names a member reaches, transitively.
#[test]
fn stale_from_name_reaches_stored_todo_names() {
    let mut c = cb();
    c.define("(def one 1)\n(def two (+ one 1))\n(def three (+ two 1))\n(def other 5)")
        .unwrap();
    assert!(
        c.stale_from_names(&["three"]).unwrap().is_empty(),
        "no todo, nothing walked"
    );
    c.update("one", "(def one \"s\")").unwrap();
    assert_eq!(c.todo().unwrap().len(), 1, "two is in todo");
    let s = c.stale_from_names(&["three"]).unwrap();
    assert_eq!(s.len(), 1, "{s:?}");
    assert_eq!((s[0].kind, s[0].name.as_str()), (Kind::Term, "two"));
    assert!(s[0].reason.starts_with("type.mismatch"), "{}", s[0].reason);
    assert_eq!(
        c.stale_from_names(&["two"]).unwrap().len(),
        1,
        "the member itself counts"
    );
    assert!(c.stale_from_names(&["other"]).unwrap().is_empty());
    assert_eq!(
        c.stale_from_names(&["other", "three", "nope"])
            .unwrap()
            .len(),
        1
    );
    assert_eq!(c.stale_from_main("three").unwrap().len(), 1);
    assert!(c.stale_from_main("nope").unwrap().is_empty());
}

/// A1 T7: a hole's todo entries are not stale code (`eval.hole` and `build.has_holes` say it).
#[test]
fn holes_are_not_stale() {
    let mut c = cb();
    c.define("(def inc (fn (x) (+ x ?)))\n(def main (fn () (inc 1)))")
        .unwrap();
    assert!(!c.todo().unwrap().is_empty());
    assert!(c.stale_from_main("main").unwrap().is_empty());
}

#[test]
fn hashes_print_short_and_resolve_from_prefixes() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def one 1)\n(def two (+ one 1))").unwrap();
    let item = cb.view("one").unwrap().item;
    let short = cb.short_hash(&item.hash).unwrap();
    assert!(
        short.len() >= 8 && item.hash.to_string().starts_with(&short),
        "{short}"
    );
    for q in [
        short.clone(),
        format!("#{short}"),
        format!("{short}:0"),
        format!("#{short}:0"),
        item.hash.to_string(),
        format!("#{}", item.hash),
    ] {
        assert_eq!(cb.view(&q).unwrap().item.hash, item.hash, "{q}");
    }
    // Dependents and dependencies take prefixes through the same lookup.
    assert_eq!(cb.dependents(&short).unwrap()[0].name, "two");
    let two = cb.short_hash(&cb.view("two").unwrap().item.hash).unwrap();
    assert_eq!(cb.dependencies(&two).unwrap()[0].name, "one");
    // Fewer than 8 digits is not a prefix (Q6), nor is a member index past the group's end.
    assert_eq!(cb.view(&short[..7]).unwrap_err().code, "store.not_found");
    assert_eq!(
        cb.view(&format!("#{}", &short[..7])).unwrap_err().code,
        "store.not_found"
    );
    assert_eq!(
        cb.view(&format!("{short}:5")).unwrap_err().code,
        "store.not_found"
    );
    // A defined name wins over a hash prefix it happens to spell (one starting with a letter,
    // so that it can be a name).
    let src: String = (0..20).map(|i| format!("(def k{i} {i})\n")).collect();
    cb.define(&src).unwrap();
    let spelled = (0..20)
        .map(|i| cb.view(&format!("k{i}")).unwrap().item.hash)
        .map(|h| cb.short_hash(&h).unwrap())
        .find(|s| s.starts_with(|c: char| c.is_ascii_lowercase()))
        .expect("a hash starting with a letter");
    assert_ne!(cb.view(&spelled).unwrap().item.name, spelled);
    let name = format!("(def {spelled} 7)");
    cb.define(&name).unwrap();
    assert_eq!(cb.view(&spelled).unwrap().source, name);
}

/// `history` takes a hash prefix as `view` does: the history of its member's current name; a
/// member with no current name has none (A1 T9).
#[test]
fn history_takes_a_hash_prefix() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    let old = c.view("f").unwrap().item.hash;
    c.update("f", "(def f 2)").unwrap();
    let new = c.view("f").unwrap().item.hash;
    let short = c.short_hash(&new).unwrap();
    for q in [
        short.clone(),
        format!("#{short}"),
        format!("{short}:0"),
        new.to_string(),
    ] {
        let h = c.history(&q).unwrap();
        assert_eq!(h, c.history("f").unwrap(), "{q}");
        assert_eq!(h.len(), 2, "{q}");
    }
    // The old version has no current name: nothing to show.
    let old_short = c.short_hash(&old).unwrap();
    assert_eq!(c.history(&old_short).unwrap_err().code, "store.not_found");
    // A name never bound has no entries (the `history` tool says `store.not_found`).
    assert!(c.history("nope").unwrap().is_empty());
}

/// A prelude member's hash prefix is no "old version": `history` gives what the prelude name
/// has (A1 T9 review).
#[test]
fn history_of_a_prelude_member_prefix() {
    let mut c = cb();
    c.define("(def x (Some 1))").unwrap();
    let deps = c.dependencies("x").unwrap();
    let item = deps
        .iter()
        .find(|i| i.name == "Option")
        .unwrap_or_else(|| panic!("{deps:?}"))
        .clone();
    let short = c.short_hash(&item.hash).unwrap();
    let q = match item.idx {
        0 => short,
        i => format!("{short}:{i}"),
    };
    match c.history(&q) {
        Ok(h) => assert!(h.is_empty(), "{q}: {h:?}"),
        Err(d) => {
            assert!(!d.message.contains("old version"), "{d:?}");
            assert_eq!(d.hint.as_deref(), Some("it is the built-in type `Option`"));
        }
    }
}

/// A display name `Name#prefix` matching many versions lists at most 10, as a hash prefix does
/// (A1 Q6, T9 review).
#[test]
fn a_display_name_ambiguity_lists_at_most_10() {
    let mut c = cb();
    c.define("(def f 0)").unwrap();
    for i in 1..=11 {
        c.update("f", &format!("(def f {i})")).unwrap();
    }
    let d = c.view("f#").unwrap_err();
    assert_eq!(d.code, "store.ambiguous");
    assert_eq!(d.message.matches(" (f").count(), 10, "{d:?}");
    assert!(d.message.ends_with(", and more"), "{d:?}");
}

/// An old member viewed by hash is laid out like a current one (PP1).
#[test]
fn viewing_an_old_member_by_hash_pretty_prints_it() {
    let mut c = cb();
    c.define(&format!(
        "{LIST}\n(def total (fn (xs) (match xs ((Nil) 0) \
         ((Cons x r) (let ((rest (total r)) (doubled (* 2 x))) (+ doubled rest))))))"
    ))
    .unwrap();
    let before = c.view("total").unwrap();
    assert!(before.source.lines().count() > 1, "{}", before.source);
    c.update("total", "(def total (fn (xs) 0))").unwrap();
    let old = c.history("total").unwrap()[0].new.unwrap();
    let by_hash = c.view(&old.hash.to_string()).unwrap();
    assert_eq!(by_hash.source, before.source);
    assert_eq!(by_hash.item.hash, before.item.hash);
}

/// A namespaced old member viewed by hash is written with its full stored names and no
/// namespace header, and laid out like a current one (PP1 review).
#[test]
fn viewing_a_namespaced_old_member_by_hash_pretty_prints_full_names() {
    let mut c = cb();
    c.define(&format!(
        "(namespace geo)\n{LIST}\n(def total (fn (xs) (match xs ((Nil) 0) \
         ((Cons x r) (let ((rest (total r)) (doubled (* 2 x))) (+ doubled rest))))))"
    ))
    .unwrap();
    c.update("geo.total", "(def geo.total (fn (xs) 0))")
        .unwrap();
    let old = c.history("geo.total").unwrap()[0].new.unwrap();
    let by_hash = c.view(&old.hash.to_string()).unwrap();
    assert_eq!(
        by_hash.source,
        "(def geo.total\n  \
         (fn (xs)\n    \
         (match xs\n      \
         ((geo.Nil) 0)\n      \
         ((geo.Cons x r)\n        \
         (let ((rest (geo.total r)) (doubled (* 2 x))) (+ doubled rest))))))"
    );
}
