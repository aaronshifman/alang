//! A dry run (W1a §1): the real call's result or errors, with nothing kept.

use alang_store::*;

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    c
}

/// Everything a mutation could change that a reader sees: names, todo, and the name log.
fn state(c: &Codebase, names: &[&str]) -> String {
    let history: Vec<_> = names.iter().map(|n| c.history(n).unwrap()).collect();
    format!("{:?}", (c.ls("").unwrap(), c.todo().unwrap(), history))
}

#[test]
fn a_dry_run_update_reports_what_the_real_one_does_and_keeps_nothing() {
    let mut c = cb("(def one 1)\n(def two (+ one 1))");
    let before = state(&c, &["one", "two"]);
    let dry = c.dry_run(|c| c.update("one", "(def one \"s\")")).unwrap();
    assert_eq!(dry.moved[0].name, "one");
    assert_eq!(dry.moved[0].old_type.as_deref(), Some("Int"));
    assert_eq!(dry.moved[0].new_type.as_deref(), Some("String"));
    assert_eq!(dry.todo[0].name, "two");
    assert_eq!(state(&c, &["one", "two"]), before);
    let real = c.update("one", "(def one \"s\")").unwrap();
    assert_eq!(real, dry);
    assert_ne!(state(&c, &["one", "two"]), before);
}

#[test]
fn a_dry_run_define_leaves_a_new_name_unbound() {
    let mut c = cb("(def one 1)");
    let before = state(&c, &["one", "fresh"]);
    let dry = c.dry_run(|c| c.define("(def fresh (+ one 1))")).unwrap();
    assert_eq!(dry.items[0].name, "fresh");
    assert_eq!(state(&c, &["one", "fresh"]), before);
    assert_eq!(c.view("fresh").unwrap_err().code, "store.not_found");
    // Nor is its hash stored.
    let hash = dry.items[0].hash.to_string();
    assert_eq!(c.view(&hash).unwrap_err().code, "store.not_found");
    assert_eq!(c.define("(def fresh (+ one 1))").unwrap(), dry);
    assert!(c.view(&hash).is_ok(), "the real define stores that hash");
}

#[test]
fn a_dry_run_fill_keeps_the_hole() {
    let mut c = cb("(def f : (-> Int Int) (fn (x) (+ x ?)))");
    let before = state(&c, &["f"]);
    let dry = c.dry_run(|c| c.fill("f", "1", "x")).unwrap();
    assert_eq!(dry.moved[0].name, "f");
    assert!(dry.todo.is_empty(), "{dry:?}");
    assert_eq!(state(&c, &["f"]), before);
    assert_eq!(c.view("f").unwrap().holes.len(), 1);
    assert_eq!(c.fill("f", "1", "x").unwrap(), dry);
}

#[test]
fn a_failing_dry_run_returns_the_real_error_and_keeps_nothing() {
    let mut c = cb("(def one 1)\n(def two (+ one 1))");
    let before = state(&c, &["one", "two"]);
    let cases: [(&str, &str); 3] = [
        ("one", "(def one (+ 1 \"s\"))"),
        ("nope", "(def nope 1)"),
        ("one", "(def other 1)"),
    ];
    for (name, src) in cases {
        let dry = c.dry_run(|c| c.update(name, src)).unwrap_err();
        assert_eq!(state(&c, &["one", "two"]), before, "{src}");
        let real = c.update(name, src).unwrap_err();
        assert_eq!(dry, real, "{src}");
    }
    let dry = c.dry_run(|c| c.define("(def one 2)")).unwrap_err();
    assert_eq!(dry, c.define("(def one 2)").unwrap_err());
    let dry = c.dry_run(|c| c.fill("one", "1", "2")).unwrap_err();
    assert_eq!(dry, c.fill("one", "1", "2").unwrap_err());
    assert_eq!(state(&c, &["one", "two"]), before);
}
