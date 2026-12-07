//! Typed holes (TH1) against the real std: defining a definition with a hole computes its
//! report, candidate fills included, over every visible global. That must stay fast with std
//! installed. alang-store's tests/holes.rs has the lifecycle tests, without std.

use std::time::{Duration, Instant};

use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn std_image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

#[test]
fn defining_a_hole_of_a_common_type_is_fast_with_std() {
    let mut c = std_image();
    let start = Instant::now();
    let d = c
        .define(
            "(use std.list)\n\
             (def evens : (-> (List Int) (List Int)) (fn (xs) (filter (fn (x) (> x 0)) ?)))\n\
             (def grow : (-> (List Int) (List Int)) (fn (xs) ?))",
        )
        .unwrap_or_else(|d| panic!("{d:?}"));
    let took = start.elapsed();
    let names: Vec<&str> = d.todo.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(names, ["evens", "grow"], "{:?}", d.todo);
    // Types print in full, as `Item::type_text` does.
    assert_eq!(
        d.todo[1].reason,
        "type.hole: `grow` has 1 hole: ?1 : (lib.std.list.List Int)"
    );
    // Debug builds; the budget is 2 s, with a generous margin under it.
    assert!(
        took < Duration::from_millis(1500),
        "define with holes took {took:?}"
    );
    eprintln!("define with holes over std took {took:?}");
}

/// Binding checks each name against the `holes` table by primary key: an image that ever had a
/// hole installs std as fast as a fresh one (no walk of each member's dependencies).
#[test]
fn installing_std_after_a_fill_is_not_slower() {
    let time_install = |c: &mut Codebase| {
        let start = Instant::now();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        start.elapsed()
    };
    let fresh = time_install(&mut Codebase::open_in_memory().unwrap());
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f : (-> Int Int) (fn (x) ?)) (def g (fn (y) (f y)))")
        .unwrap();
    c.update("f", "(def f : (-> Int Int) (fn (x) (+ x 1)))")
        .unwrap();
    assert!(c.todo().unwrap().is_empty());
    let after = time_install(&mut c);
    eprintln!("std install: fresh {fresh:?}, after a hole {after:?}");
    assert!(
        after < fresh * 2 + Duration::from_millis(500),
        "fresh {fresh:?}, after a hole {after:?}"
    );
}
