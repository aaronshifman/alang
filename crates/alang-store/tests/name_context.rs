//! `Codebase::name_context` (W1a §2): one name's surroundings, without bodies.

use alang_store::*;

const FIX: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fsort (fn (xs) (isort xs)))
(refines agree fsort isort)
(def twice (fn (n) (* 2 n)))
(spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))
(law twice-add (fn (n) (eq (twice n) (+ n n))))
(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))
(def spin (fn (n) (if (<= n 0) 0 (spin (- n 1)))))
(assume-total down)";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(FIX).unwrap();
    c
}

fn names(items: &[Item]) -> Vec<&str> {
    items.iter().map(|i| i.name.as_str()).collect()
}

fn dependent_names(ds: &[Dependent]) -> Vec<&str> {
    ds.iter().map(|d| d.name.as_str()).collect()
}

#[test]
fn a_definition_with_a_spec_a_law_and_a_lock() {
    let mut c = cb();
    c.note_add("twice", "doubles").unwrap();
    c.lock("twice").unwrap();
    let x = c.name_context("twice").unwrap();
    assert_eq!((x.item.kind, x.item.name.as_str()), (Kind::Term, "twice"));
    assert_eq!(x.item.type_text, "(-> Int Int)");
    assert!(x.current);
    assert_eq!((x.notes, x.holes, x.todo.as_deref()), (1, 0, None));
    assert_eq!(
        x.spec_rows,
        vec![("twice/even".to_string(), Some(LockState::Locked))]
    );
    assert_eq!(x.laws, ["twice-add"]);
    assert!(x.refines.is_empty());
    // As `dependents` lists them: the law, not the spec row (bound to `twice` by name).
    assert_eq!(dependent_names(&x.dependents), ["twice-add"]);
    assert_eq!(x.lock, None, "a term has no lock of its own");
    // A spec row's own lock.
    let row = c.name_context("twice/even").unwrap();
    assert_eq!(row.item.kind, Kind::Spec);
    assert_eq!(row.lock, Some(LockState::Locked));
    // As `dependencies` lists them: a spec row is bound to its target by name, not by a
    // dependency row.
    assert_eq!(row.dependencies, c.dependencies("twice/even").unwrap());
}

#[test]
fn refines_laws_and_effect_rows_and_claims() {
    let mut c = cb();
    let x = c.name_context("fsort").unwrap();
    assert_eq!(x.refines, ["agree"]);
    assert!(x.laws.is_empty());
    assert_eq!(names(&x.dependencies), ["List", "isort"]);
    assert_eq!(x.dependencies, c.dependencies("fsort").unwrap());
    // The type has its effect row.
    assert_eq!(
        c.name_context("spin").unwrap().item.type_text,
        "(-> Int (! [div] Int))"
    );
    c.lock("down").unwrap();
    let d = c.name_context("down").unwrap();
    assert_eq!(d.item.type_text, "(-> Int Int)");
    let a = d.assumption.expect("down's claim");
    assert!(!a.stale);
    assert_eq!(a.lock, Some(LockState::Locked));
}

#[test]
fn a_data_type() {
    let c = cb();
    let x = c.name_context("List").unwrap();
    assert_eq!(x.item.kind, Kind::Data);
    let dependents = dependent_names(&x.dependents);
    assert!(dependents.contains(&"ins"), "{dependents:?}");
    assert!(x.spec_rows.is_empty() && x.assumption.is_none() && x.lock.is_none());
}

#[test]
fn todo_reasons_of_the_name_and_its_dependents() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f : (-> Int Int) (fn (x) (+ x ?)))\n(def g (fn (y) (f y)))")
        .unwrap();
    let x = c.name_context("f").unwrap();
    assert_eq!(x.holes, 1);
    assert!(x.todo.as_deref().unwrap().starts_with("type.hole"), "{x:?}");
    let g = &x.dependents[0];
    assert_eq!(g.name, "g");
    assert!(
        g.todo
            .as_deref()
            .unwrap()
            .starts_with("type.hole_dependency"),
        "{g:?}"
    );
}

#[test]
fn an_old_member_by_hash_prefix() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def one 1)\n(def two (+ one 1))").unwrap();
    let old = c.view("one").unwrap().item.hash.to_string();
    c.update("one", "(def one \"s\")").unwrap();
    let x = c.name_context(&old[..12]).unwrap();
    assert!(!x.current);
    assert_eq!(x.item.hash.to_string(), old);
    assert!(x.todo.is_none() && x.spec_rows.is_empty());
    let two = x
        .dependents
        .iter()
        .find(|d| d.name == "two")
        .expect("two still uses the old one");
    assert_eq!(two.kind, Kind::Term);
    assert!(
        two.todo.as_deref().unwrap().starts_with("type.mismatch"),
        "{two:?}"
    );
    // A current name by prefix is that name.
    let now = c.view("one").unwrap().item.hash.to_string();
    assert_eq!(
        c.name_context(&now[..12]).unwrap(),
        c.name_context("one").unwrap()
    );
    assert_eq!(c.name_context("nope").unwrap_err().code, "store.not_found");
}

#[test]
fn dependents_are_all_listed_sorted_with_unnamed_ones_by_display_name() {
    let mut c = Codebase::open_in_memory().unwrap();
    let mut src = String::from("(def base 1)\n");
    for i in (0..60).rev() {
        src.push_str(&format!("(def u{i:02} (+ base {i}))\n"));
    }
    c.define(&src).unwrap();
    let x = c.name_context("base").unwrap();
    let got = dependent_names(&x.dependents);
    let want: Vec<String> = (0..60).map(|i| format!("u{i:02}")).collect();
    assert_eq!(got, want);
    assert!(
        x.dependents
            .iter()
            .all(|d| d.kind == Kind::Term && d.todo.is_none())
    );
    // A dependent that lost its name shows as `Name#hash`, as `dependents` shows it.
    let before = c.view("u00").unwrap().item.hash;
    c.update("u00", "(def u00 7)").unwrap();
    let x = c.name_context("base").unwrap();
    let old = x
        .dependents
        .iter()
        .find(|d| d.at.hash == before)
        .expect("the old u00 still refers to base");
    assert_eq!(old.name, format!("u00#{}", before.short()));
    let listed: Vec<String> = c
        .dependents("base")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(dependent_names(&x.dependents), listed);
}

#[test]
fn a_dependent_bound_to_two_names_is_listed_under_each() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def base 1)\n(def b (+ base 2))\n(def a (+ base 2))")
        .unwrap();
    assert_eq!(
        c.view("a").unwrap().item.hash,
        c.view("b").unwrap().item.hash,
        "one member, two names"
    );
    let x = c.name_context("base").unwrap();
    assert_eq!(dependent_names(&x.dependents), ["a", "b"]);
    let listed: Vec<(Kind, String)> = c
        .dependents("base")
        .unwrap()
        .into_iter()
        .map(|i| (i.kind, i.name))
        .collect();
    let got: Vec<(Kind, String)> = x
        .dependents
        .iter()
        .map(|d| (d.kind, d.name.clone()))
        .collect();
    assert_eq!(got, listed);
}
