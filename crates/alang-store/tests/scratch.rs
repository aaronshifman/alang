#![allow(clippy::result_large_err)]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use alang_store::{Codebase, Hash, Kind, MemberRef};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def inc (fn (x) (+ x 1)))
(def twice (fn (x) (inc (inc x))))
(def id (fn (xs) xs))
(spec id : (forall (a) (-> (List a) (List a))) (prop same (fn (xs) (eq (id xs) xs))))
(law grows (fn (x) (> (twice x) x)))";

fn temp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alang-scratch-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Every row of every table, as text, for comparing whole databases.
fn dump(path: &Path) -> Vec<String> {
    let conn = rusqlite::Connection::open(path).unwrap();
    let tables: Vec<String> = conn
        .prepare("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name")
        .unwrap()
        .query_map([], |r| r.get(0))
        .unwrap()
        .map(|r| r.unwrap())
        .collect();
    let mut out = Vec::new();
    for t in tables {
        let mut stmt = conn.prepare(&format!("SELECT * FROM \"{t}\"")).unwrap();
        let n = stmt.column_count();
        let rows = stmt
            .query_map([], |r| {
                Ok((0..n)
                    .map(|i| format!("{:?}", r.get::<_, rusqlite::types::Value>(i).unwrap()))
                    .collect::<Vec<_>>()
                    .join("|"))
            })
            .unwrap();
        let mut rows: Vec<String> = rows.map(|r| format!("{t}: {}", r.unwrap())).collect();
        rows.sort();
        out.extend(rows);
    }
    out
}

#[test]
fn scratch_changes_nothing() {
    let dir = temp("nothing");
    let path = dir.join("c.db");
    let mut c = Codebase::open(&path).unwrap();
    c.define(BASE).unwrap();
    c.lock("id").unwrap();
    let before = dump(&path);
    let r = c
        .scratch(|c| {
            c.update("id", "(def id (fn (xs) (Nil)))").unwrap();
            c.define("(def fresh 1)").unwrap();
            c.rename(Kind::Term, "inc", "bump").unwrap();
            c.note_add("twice", "a note").unwrap();
            c.view("fresh").unwrap().source
        })
        .unwrap();
    assert_eq!(r, "(def fresh 1)");
    assert_eq!(dump(&path), before);
    assert!(c.view("fresh").is_err());
    // Mutations after a scratch commit as usual.
    c.define("(def kept 2)").unwrap();
    drop(c);
    assert!(Codebase::open(&path).unwrap().view("kept").is_ok());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_panic_inside_scratch_still_rolls_back() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    let r = catch_unwind(AssertUnwindSafe(|| {
        c.scratch(|c| {
            c.define("(def boom 1)").unwrap();
            panic!("inside");
        })
    }));
    assert!(r.is_err());
    assert!(c.view("boom").is_err());
    c.define("(def after 3)").unwrap();
    assert!(c.view("after").is_ok());
}

#[test]
fn depends_on_follows_dependencies() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    assert!(c.depends_on(Kind::Law, "grows", "inc").unwrap());
    assert!(c.depends_on(Kind::Law, "grows", "twice").unwrap());
    assert!(!c.depends_on(Kind::Law, "grows", "id").unwrap());
    assert_eq!(
        c.depends_on(Kind::Law, "nope", "inc").unwrap_err().code,
        "store.not_found"
    );
}

#[test]
fn adequacy_results_are_cached() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    let key = Hash::of(b"key");
    let m = MemberRef {
        hash: Hash::of(b"impl"),
        idx: 0,
    };
    assert_eq!(c.adequacy_record(key, m).unwrap(), None);
    c.record_adequacy(key, m, 100, "{\"x\":1}").unwrap();
    assert_eq!(
        c.adequacy_record(key, m).unwrap(),
        Some((100, "{\"x\":1}".to_string()))
    );
}
