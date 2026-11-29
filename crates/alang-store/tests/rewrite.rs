//! S1 (spec §7): image format 5. An image of format 4 or older was written before builtins and
//! std took their subject last; it is refused with `store.needs_rewrite`, by open and by
//! open_legacy (`alang migrate`'s opener), and nothing is written.

use std::path::PathBuf;

use alang_store::Codebase;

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
                e.message.contains(&format!("format {format}, now 5")),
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
fn a_new_image_is_format_5_and_opens_both_ways() {
    let (d, p) = image_at("current", 5);
    assert!(Codebase::open(&p).is_ok());
    assert!(Codebase::open_legacy(&p).is_ok());
    let v: i64 = rusqlite::Connection::open(&p)
        .unwrap()
        .query_row("PRAGMA user_version", [], |r| r.get(0))
        .unwrap();
    assert_eq!(v, 5);
    let _ = std::fs::remove_dir_all(&d);
}
