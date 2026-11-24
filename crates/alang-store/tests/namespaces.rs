#![allow(clippy::result_large_err)]

use alang_store::*;

fn cb() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

#[test]
fn a_types_namespace_is_not_part_of_its_hash() {
    let mut a = cb();
    let mut b = cb();
    let da = a
        .define("(data geo.Shape (geo.Circle Float) (geo.Square Float))")
        .unwrap();
    let db = b
        .define("(data Shape (Circle Float) (Square Float))")
        .unwrap();
    assert_eq!(da.items[0].hash, db.items[0].hash);
    let env = a.env().unwrap();
    assert!(env.ctors.contains_key("geo.Circle"));
    assert!(!env.ctors.contains_key("Circle"));
    // An empty type is tagged with its last segment only.
    let ea = a.define("(data geo.Void)").unwrap();
    let eb = b.define("(data Void)").unwrap();
    assert_eq!(ea.items[0].hash, eb.items[0].hash);
}
