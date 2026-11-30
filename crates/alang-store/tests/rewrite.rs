//! S1 (spec §7): image format 5. An image of format 4 or older was written before builtins and
//! std took their subject last; it is refused with `store.needs_rewrite`, by open and by
//! open_legacy (`alang migrate`'s opener), and nothing is written.

use std::path::PathBuf;

use alang_store::{Codebase, IMAGE_VERSION};

fn image_at(tag: &str, format: i64) -> (PathBuf, PathBuf) {
    let d = std::env::temp_dir().join(format!("alang-rewrite-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    let p = d.join("old.alang");
    Codebase::open(&p).unwrap().define("(def two 2)").unwrap();
    rusqlite::Connection::open(&p)
        .unwrap()
        .execute_batch(&format!("PRAGMA user_version = {format};"))
        .unwrap();
    (d, p)
}

#[test]
fn every_older_format_needs_a_rewrite() {
    for format in 0..=4 {
        let (d, p) = image_at(&format!("f{format}"), format);
        let before = std::fs::read(&p).unwrap();
        let errs = [
            Codebase::open(&p).err().expect("open refuses it"),
            Codebase::open_legacy(&p)
                .err()
                .expect("open_legacy refuses it"),
        ];
        for e in errs {
            assert_eq!(e.code, "store.needs_rewrite", "format {format}: {e:?}");
            assert!(
                e.message
                    .contains(&format!("format {format}, now {IMAGE_VERSION}")),
                "{}",
                e.message
            );
            assert!(e.message.contains("argument order"), "{}", e.message);
            assert!(
                e.message.contains("no automatic migration"),
                "{}",
                e.message
            );
            let h = e.hint.as_deref().unwrap();
            for w in [
                "alang export",
                "alang import",
                "(take n xs)",
                "alang-export 2",
                "libs/lib/std",
            ] {
                assert!(h.contains(w), "{w}: {h}");
            }
        }
        assert_eq!(
            std::fs::read(&p).unwrap(),
            before,
            "refusing writes nothing"
        );
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[test]
fn a_new_image_is_the_current_format_and_opens_both_ways() {
    let (d, p) = image_at("current", IMAGE_VERSION);
    assert!(Codebase::open(&p).is_ok());
    assert!(Codebase::open_legacy(&p).is_ok());
    let v: i64 = rusqlite::Connection::open(&p)
        .unwrap()
        .query_row("PRAGMA user_version", [], |r| r.get(0))
        .unwrap();
    assert_eq!(v, IMAGE_VERSION);
    let _ = std::fs::remove_dir_all(&d);
}

/// Every format from `REWRITE_BELOW` (5, crate-private) up to the current one needs a migration.
#[test]
fn the_formats_before_the_current_one_need_a_migration() {
    for previous in 5..IMAGE_VERSION {
        needs_a_migration_from(previous);
    }
}

fn needs_a_migration_from(previous: i64) {
    let (d, p) = image_at(&format!("previous-{previous}"), previous);
    let before = std::fs::read(&p).unwrap();
    let e = Codebase::open(&p).err().expect("open refuses it");
    assert_eq!(e.code, "store.needs_migration", "{e:?}");
    let want = format!("format {previous}, now {IMAGE_VERSION}");
    assert!(e.message.contains(&want), "{}", e.message);
    assert!(e.message.contains("alang migrate OLD NEW"), "{}", e.message);
    let h = e.hint.as_deref().unwrap();
    assert!(h.contains("left untouched"), "{h}");
    assert!(
        h.contains("lib upgrade --codebase NEW lib.std builtin"),
        "{h}"
    );
    assert_eq!(
        std::fs::read(&p).unwrap(),
        before,
        "refusing writes nothing"
    );
    // `alang migrate` reads it.
    assert!(Codebase::open_legacy(&p).is_ok());
    let _ = std::fs::remove_dir_all(&d);
}
