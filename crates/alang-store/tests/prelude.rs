#![allow(clippy::result_large_err)]

use alang_store::*;

#[test]
fn every_codebase_stores_the_prelude_group() {
    let c = Codebase::open_in_memory().unwrap();
    let g = c.data_group(&prelude_hash()).unwrap();
    assert_eq!(g.len(), 6);
    let mut ctors: Vec<String> = g
        .iter()
        .flat_map(|d| d.ctors.iter().map(|k| k.name.clone()))
        .collect();
    ctors.sort();
    assert_eq!(ctors.len(), 13);
    assert!(ctors.contains(&"Some".to_string()));
}

#[test]
fn definitions_can_use_prelude_types() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def wrap (fn (x) (Some x)))\n(def unwrap (fn (o d) (match o ((Some x) x) ((None) d))))",
    )
    .unwrap();
    let cx = c.eval_context().unwrap();
    let s = cx.env().globals.get("wrap").unwrap();
    assert_eq!(
        alang_types::type_text(&s.to_surface()),
        "(forall (a) (-> a (Option a)))"
    );
}

#[test]
fn prelude_names_cannot_be_defined() {
    let mut c = Codebase::open_in_memory().unwrap();
    let ds = c.define("(data (Pair a b) (MkPair a b))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.duplicate_type");
}

#[test]
fn opening_an_image_that_defines_a_prelude_name_fails() {
    let dir = std::env::temp_dir().join(format!("alang-prelude-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("old.alang");
    let _ = std::fs::remove_file(&path);
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define("(data (Pear a) (MkPear a))").unwrap();
    }
    // Simulate an image written before the prelude existed.
    let conn = rusqlite::Connection::open(&path).unwrap();
    conn.execute("UPDATE names SET name = 'Pair' WHERE name = 'Pear'", [])
        .unwrap();
    drop(conn);
    let d = match Codebase::open(&path) {
        Ok(_) => panic!("opened an image that defines a prelude name"),
        Err(d) => d,
    };
    assert_eq!(d.code, "store.prelude_conflict");
    assert!(d.message.contains("`Pair`"), "{}", d.message);
    let _ = std::fs::remove_dir_all(&dir);
}
