#![allow(clippy::result_large_err)]

use alang_store::*;

fn cb() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

#[test]
fn the_state_hash_ignores_the_mount_and_nested_libraries() {
    let mut a = cb();
    a.define("(namespace m)\n(data T (K Int))\n(def f (fn (x) (K x)))")
        .unwrap();
    let mut b = cb();
    b.define("(namespace other.place)\n(data T (K Int))\n(def f (fn (x) (K x)))")
        .unwrap();
    b.define("(namespace other.place.lib.dep)\n(def g 1)")
        .unwrap();
    assert_eq!(
        a.state_hash("m").unwrap(),
        b.state_hash("other.place").unwrap()
    );
    b.define("(namespace other.place)\n(def h 2)").unwrap();
    assert_ne!(
        a.state_hash("m").unwrap(),
        b.state_hash("other.place").unwrap()
    );
    assert!(a.libs().unwrap().is_empty());
}
