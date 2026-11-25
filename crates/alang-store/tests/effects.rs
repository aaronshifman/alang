use std::path::{Path, PathBuf};

use alang_store::*;

const LEGACY: &str = include_str!("fixtures/legacy-v0.sql");

fn temp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alang-effects-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// An image in the format before V3, built from the fixture's SQL dump.
fn legacy_image(dir: &Path) -> PathBuf {
    let p = dir.join("old.alang");
    let c = rusqlite::Connection::open(&p).unwrap();
    c.execute_batch(LEGACY).unwrap();
    p
}

fn user_version(p: &Path) -> i64 {
    rusqlite::Connection::open(p)
        .unwrap()
        .query_row("PRAGMA user_version", [], |r| r.get(0))
        .unwrap()
}

#[test]
fn an_old_image_needs_migration() {
    let d = temp("old");
    let p = legacy_image(&d);
    let e = Codebase::open(&p).err().expect("an old image is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(e.message.contains("alang migrate"), "{}", e.message);
    assert_eq!(user_version(&p), 0, "refusing changes nothing");
}

#[test]
fn a_new_image_is_stamped_with_the_current_version() {
    let d = temp("new");
    let p = d.join("new.alang");
    Codebase::open(&p).unwrap();
    assert_eq!(user_version(&p), 1);
    // And it opens again.
    Codebase::open(&p).unwrap();
}

#[test]
fn open_legacy_reads_an_old_image_without_changing_it() {
    let d = temp("legacy");
    let p = legacy_image(&d);
    let before = std::fs::read(&p).unwrap();
    let c = Codebase::open_legacy(&p).unwrap();
    let names: Vec<String> = c.sources().unwrap().into_iter().map(|s| s.name).collect();
    for n in ["geo.area", "geo.total", "geo.Shape", "geo.loud"] {
        assert!(names.iter().any(|m| m == n), "{n} in {names:?}");
    }
    let area = c.ls("geo.area").unwrap();
    assert_eq!(area[0].type_text, "(-> geo.Shape Int)");
    drop(c);
    assert_eq!(std::fs::read(&p).unwrap(), before);
}

#[test]
fn rows_are_part_of_a_definition_s_hash() {
    let mut a = Codebase::open_in_memory().unwrap();
    let mut b = Codebase::open_in_memory().unwrap();
    let ha = a
        .define("(def f : (-> Int (! [] Int)) (fn (x) x))")
        .unwrap()
        .items[0]
        .hash;
    let hb = b
        .define("(def f : (-> Int (! [io] Int)) (fn (x) x))")
        .unwrap()
        .items[0]
        .hash;
    assert_ne!(ha, hb);
    // The stored type keeps its rows.
    assert_eq!(b.ls("f").unwrap()[0].type_text, "(-> Int (! [io] Int))");
}

#[test]
fn a_caller_whose_row_changes_moves_with_its_callee() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g (fn (x) (f x)))")
        .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (println \"f\"))) (+ x 1))))")
        .unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(up.moved.iter().any(|m| m.name == "g"), "{:?}", up.moved);
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [io exn] Int))");
}

#[test]
fn a_caller_with_a_closed_row_goes_to_todo_when_it_no_longer_checks() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g : (-> Int (! [] Int)) (fn (x) (f x)))")
        .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (println \"f\"))) (+ x 1))))")
        .unwrap();
    let g = up
        .todo
        .iter()
        .find(|t| t.name == "g")
        .expect("g is in todo");
    assert!(g.reason.contains("type.effect_mismatch"), "{}", g.reason);
}

#[test]
fn a_change_beyond_rows_still_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g (fn (x) (f x)))")
        .unwrap();
    let up = c.update("f", "(def f (fn (x) (show x)))").unwrap();
    assert!(up.todo.iter().any(|t| t.name == "g"), "{:?}", up.todo);
}

#[test]
fn a_stored_negative_data_type_is_negative_when_loaded() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data Rec (R (-> Rec (! [] Int))))\n(data Stream (S Int (-> Unit (! [] Stream))))")
        .unwrap();
    // A later batch sees the types through the view, rebuilt from the store.
    c.define("(def w (fn (r) (match r ((R g) (g r)))))\n(def hd (fn (s) (match s ((S x _) x))))")
        .unwrap();
    assert_eq!(c.ls("w").unwrap()[0].type_text, "(-> Rec (! [div] Int))");
    assert_eq!(c.ls("hd").unwrap()[0].type_text, "(-> Stream Int)");
}

const CELLS: &str = "(def ints : (Ref Int) (ref 0))\n\
     (def cell : (Ref (-> Int (! [st] Int))) (ref (fn (x) x)))";

#[test]
fn a_caller_moves_with_div_when_its_callee_reads_a_function_from_the_heap() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(CELLS).unwrap();
    c.define("(def f (fn (x) (let ((u (ref-get ints))) (+ x 1))))\n(def g (fn (x) (f x)))")
        .unwrap();
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [st] Int))");
    let up = c
        .update("f", "(def f (fn (x) (let ((u (ref-get cell))) (+ x 1))))")
        .unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(up.moved.iter().any(|m| m.name == "g"), "{:?}", up.moved);
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [st div] Int))");
}

#[test]
fn a_closed_caller_goes_to_todo_when_its_callee_reads_a_function_from_the_heap() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(CELLS).unwrap();
    c.define(
        "(def f (fn (x) (let ((u (ref-get ints))) (+ x 1))))\n\
         (def g : (-> Int (! [st] Int)) (fn (x) (f x)))",
    )
    .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (ref-get cell))) (+ x 1))))")
        .unwrap();
    let g = up
        .todo
        .iter()
        .find(|t| t.name == "g")
        .expect("g is in todo");
    assert!(g.reason.contains("type.effect_mismatch"), "{}", g.reason);
}
