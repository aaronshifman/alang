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
    let ph = prelude_hash().0.to_vec();
    conn.execute("DELETE FROM members WHERE hash = ?1", [&ph])
        .unwrap();
    conn.execute("DELETE FROM groups WHERE hash = ?1", [&ph])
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

fn temp_path(tag: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    let dir = std::env::temp_dir().join(format!("alang-prelude-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("img.alang");
    let _ = std::fs::remove_file(&path);
    (dir, path)
}

#[test]
fn opening_the_same_file_twice_works() {
    let (dir, path) = temp_path("twice");
    drop(Codebase::open(&path).unwrap());
    let c = Codebase::open(&path).unwrap();
    assert_eq!(c.data_group(&prelude_hash()).unwrap().len(), 6);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_read_only_image_with_the_prelude_opens() {
    use std::os::unix::fs::PermissionsExt;
    let (dir, path) = temp_path("ro");
    drop(Codebase::open(&path).unwrap());
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o444)).unwrap();
    let writable = std::fs::OpenOptions::new().write(true).open(&path).is_ok();
    if !writable {
        // Not root: the file really is read-only.
        assert!(Codebase::open(&path).is_ok());
    }
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn opening_an_image_with_a_prelude_constructor_name_fails() {
    let (dir, path) = temp_path("ctor");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define("(data (Pear a) (MkPear a))").unwrap();
    }
    let conn = rusqlite::Connection::open(&path).unwrap();
    let (h, i): (Vec<u8>, u32) = conn
        .query_row(
            "SELECT hash, idx FROM names WHERE kind = 'data' AND name = 'Pear'",
            [],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .unwrap_or_else(|_| {
            conn.query_row("SELECT hash, idx FROM names WHERE name = 'Pear'", [], |r| {
                Ok((r.get(0)?, r.get(1)?))
            })
            .unwrap()
        });
    let bytes: Vec<u8> = conn
        .query_row("SELECT bytes FROM groups WHERE hash = ?1", [&h], |r| {
            r.get(0)
        })
        .unwrap();
    let mut group = decode_data_group(&bytes).unwrap();
    group[i as usize].ctors[0].name = "Some".to_string();
    let (hashed, idx) = hash_data_group(group);
    let new_h = hashed.hash.0.to_vec();
    conn.execute(
        "INSERT INTO groups (hash, kind, bytes) SELECT ?1, kind, ?2 FROM groups WHERE hash = ?3",
        rusqlite::params![new_h, hashed.bytes, h],
    )
    .unwrap();
    conn.execute(
        "INSERT INTO members (hash, idx, kind, display_name, source, first_order) \
         SELECT ?1, ?2, kind, display_name, source, first_order FROM members WHERE hash = ?3 AND idx = ?4",
        rusqlite::params![new_h, idx[i as usize], h, i],
    )
    .unwrap();
    conn.execute(
        "UPDATE names SET hash = ?1, idx = ?2 WHERE name = 'Pear'",
        rusqlite::params![new_h, idx[i as usize]],
    )
    .unwrap();
    // Make it look like an image from before the prelude existed.
    let ph = prelude_hash().0.to_vec();
    conn.execute("DELETE FROM members WHERE hash = ?1", [&ph])
        .unwrap();
    conn.execute("DELETE FROM groups WHERE hash = ?1", [&ph])
        .unwrap();
    drop(conn);
    let d = match Codebase::open(&path) {
        Ok(_) => panic!("opened an image with a clashing constructor"),
        Err(d) => d,
    };
    assert_eq!(d.code, "store.prelude_conflict");
    assert!(
        d.message.contains("constructor `Some` of `Pear`"),
        "{}",
        d.message
    );
    // The refused open left the image untouched.
    let conn = rusqlite::Connection::open(&path).unwrap();
    let n: i64 = conn
        .query_row("SELECT COUNT(*) FROM groups WHERE hash = ?1", [&ph], |r| {
            r.get(0)
        })
        .unwrap();
    assert_eq!(n, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_prelude_hash_is_pinned() {
    // Changing PRELUDE changes every image's prelude hash. Update this deliberately.
    assert_eq!(
        format!("{}", prelude_hash()),
        "5adc1ee582e4fce8a6598cb0bbbfc95d50220fd051212a0714077d5fe3aecd0a"
    );
}

#[test]
fn the_net_prelude_hash_is_pinned() {
    // Changing PRELUDE_NET changes the net group's hash in every image. Update this deliberately.
    assert_eq!(
        format!("{}", net_prelude_hash()),
        "e92c19b006f3cf81466678c76e80bdce4d45aaafae7fa77a4585513231275533"
    );
}

#[test]
fn every_codebase_stores_net_error() {
    let c = Codebase::open_in_memory().unwrap();
    let g = c.data_group(&net_prelude_hash()).unwrap();
    assert_eq!(g.len(), 1);
    let ctors: Vec<String> = g[0].ctors.iter().map(|k| k.name.clone()).collect();
    assert_eq!(ctors.len(), 9);
    assert!(ctors.contains(&"HostNotFound".to_string()));
    assert!(ctors.contains(&"NetOther".to_string()));
}

#[test]
fn net_error_constructors_cannot_be_reused() {
    let mut c = Codebase::open_in_memory().unwrap();
    let ds = c.define("(data T (Closed))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.duplicate_ctor", "{ds:#?}");
    let ds = c.define("(namespace geo) (data T (Busy))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.reserved_name", "{ds:#?}");
}

#[test]
fn the_tls_prelude_hash_is_pinned() {
    // Changing PRELUDE_TLS changes the tls group's hash in every image. Update this deliberately.
    assert_eq!(
        format!("{}", tls_prelude_hash()),
        "ed011df63e6ce167abd111609336281a0ba62fe98c61cf17c55b8cdff1846e1b"
    );
}

#[test]
fn every_codebase_stores_tls_error() {
    let c = Codebase::open_in_memory().unwrap();
    let g = c.data_group(&tls_prelude_hash()).unwrap();
    assert_eq!(g.len(), 1);
    let ctors: Vec<String> = g[0].ctors.iter().map(|k| k.name.clone()).collect();
    assert_eq!(
        ctors,
        [
            "TlsNet",
            "BadCert",
            "NameMismatch",
            "Expired",
            "UntrustedRoot",
            "Handshake"
        ]
    );
}

#[test]
fn tls_error_constructors_cannot_be_reused() {
    let mut c = Codebase::open_in_memory().unwrap();
    let ds = c.define("(data T (Expired))").unwrap_err();
    assert_eq!(ds[0].code, "resolve.duplicate_ctor", "{ds:#?}");
    let ds = c
        .define("(namespace geo) (data T (Handshake String))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.reserved_name", "{ds:#?}");
}

#[test]
fn a_type_cannot_be_renamed_to_a_prelude_name() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data Foo (Foo Int))").unwrap();
    let builtin = c.rename(Kind::Data, "Foo", "Int").unwrap_err();
    let ds = c.rename(Kind::Data, "Foo", "Option").unwrap_err();
    assert_eq!(ds[0].code, builtin[0].code);
    let ds = c.rename(Kind::Data, "Foo", "NetError").unwrap_err();
    assert_eq!(ds[0].code, builtin[0].code);
    let ds = c.rename(Kind::Data, "Foo", "TlsError").unwrap_err();
    assert_eq!(ds[0].code, builtin[0].code);
    let ds = c.rename(Kind::Data, "Foo", "TlsConn").unwrap_err();
    assert_eq!(ds[0].code, builtin[0].code);
    // The refused rename left the image working.
    c.define("(def one (fn () (Some 1)))").unwrap();
}

#[test]
fn sendable_flags_survive_storage() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def fork (fn (s f) (spawn f s)))").unwrap();
    let ds = c
        .define("(def bad (fn () (scope (fn (s) (fork s (fn () (ref 1)))))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "type.not_sendable", "{ds:#?}");
    assert!(ds[0].message.starts_with("`fork`: "), "{}", ds[0].message);
}

#[test]
fn opening_an_image_with_a_concurrency_type_name_fails() {
    let (dir, path) = temp_path("chan");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define("(data Pipe (Pipe Int))").unwrap();
    }
    // Simulate an image written before `Chan` was a built-in type.
    let conn = rusqlite::Connection::open(&path).unwrap();
    conn.execute("UPDATE names SET name = 'Chan' WHERE name = 'Pipe'", [])
        .unwrap();
    drop(conn);
    let d = match Codebase::open(&path) {
        Ok(_) => panic!("opened an image that defines `Chan`"),
        Err(d) => d,
    };
    assert_eq!(d.code, "store.prelude_conflict");
    assert!(d.message.contains("`Chan`"), "{}", d.message);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn opening_an_image_with_a_bytes_type_name_fails() {
    let (dir, path) = temp_path("bytes");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define("(data Blob (Blob Int))").unwrap();
    }
    // Simulate an image written before `Bytes` was a built-in type.
    let conn = rusqlite::Connection::open(&path).unwrap();
    conn.execute("UPDATE names SET name = 'Bytes' WHERE name = 'Blob'", [])
        .unwrap();
    drop(conn);
    let d = match Codebase::open(&path) {
        Ok(_) => panic!("opened an image that defines `Bytes`"),
        Err(d) => d,
    };
    assert_eq!(d.code, "store.prelude_conflict");
    assert!(d.message.contains("`Bytes`"), "{}", d.message);
    let _ = std::fs::remove_dir_all(&dir);
}
