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

pub const MYLIB: &str = "(namespace mylib)\n(data Box (MkBox Int))\n\
    (def unbox (fn (b) (match b ((MkBox n) n))))\n(def twice (fn (n) (internal.dbl n)))";
pub const MYLIB_INTERNAL: &str = "(namespace mylib.internal)\n(def dbl (fn (n) (* 2 n)))";

fn mylib() -> Codebase {
    let mut c = cb();
    c.define(MYLIB_INTERNAL).unwrap();
    c.define(MYLIB).unwrap();
    c
}

#[test]
fn pack_writes_relative_names_and_the_state() {
    let c = mylib();
    let b = c.pack("mylib", None, Some("1.0.0")).unwrap();
    assert_eq!(b.manifest.name, "mylib");
    assert_eq!(b.manifest.version, "1.0.0");
    assert_eq!(b.manifest.state, c.state_hash("mylib").unwrap());
    let names: Vec<(Kind, &str)> = b
        .sources
        .iter()
        .map(|s| (s.kind, s.name.as_str()))
        .collect();
    assert_eq!(
        names,
        vec![
            (Kind::Data, "Box"),
            (Kind::Term, "internal.dbl"),
            (Kind::Term, "twice"),
            (Kind::Term, "unbox")
        ]
    );
    assert_eq!(b.sources[0].source, "(data Box (MkBox Int))");
    assert_eq!(
        b.sources[1].source,
        "(namespace internal)\n(def dbl (fn (n) (* 2 n)))"
    );
    // The shortest suffix that resolves back against the library's relative scope, as N1's
    // export prints `mylib.twice` too.
    assert_eq!(b.sources[2].source, "(def twice (fn (n) (dbl n)))");
    assert_eq!(
        b.sources[3].source,
        "(def unbox (fn (b) (match b ((MkBox n) n))))"
    );
    assert!(b.deps.is_empty());
    assert!(b.manifest.deps.is_empty());
}

#[test]
fn pack_carries_props_and_notes_with_relative_names() {
    let mut c = mylib();
    c.define(
        "(namespace mylib)\n(spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))\n\
         (law twice-dbl (fn (n) (eq (twice n) (internal.dbl n))))",
    )
    .unwrap();
    c.note_add("mylib.twice", "doubles").unwrap();
    let b = c.pack("mylib", None, Some("1")).unwrap();
    let spec = b.sources.iter().find(|s| s.kind == Kind::Spec).unwrap();
    assert_eq!(spec.name, "twice");
    assert_eq!(
        spec.source,
        "(spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))"
    );
    let law = b.sources.iter().find(|s| s.kind == Kind::Law).unwrap();
    assert_eq!(law.name, "twice-dbl");
    assert_eq!(
        law.source,
        "(law twice-dbl (fn (n) (eq (twice n) (dbl n))))"
    );
    assert_eq!(b.notes.len(), 1);
    assert_eq!(b.notes[0].name, "twice");
}

#[test]
fn pack_refuses_outside_references_and_bad_versions() {
    let mut c = mylib();
    c.define("(def helper 1)").unwrap();
    c.define("(namespace mylib)\n(def uses-outside (fn (x) (+ x helper)))")
        .unwrap();
    let ds = c.pack("mylib", None, Some("1")).unwrap_err();
    assert_eq!(ds[0].code, "lib.external_ref", "{ds:?}");
    assert!(ds[0].message.contains("`helper`"), "{}", ds[0].message);
    // No version and not a mount.
    let c = mylib();
    assert_eq!(
        c.pack("mylib", None, None).unwrap_err()[0].code,
        "lib.bad_bundle"
    );
    // Nothing there.
    assert_eq!(
        c.pack("nothing", None, Some("1")).unwrap_err()[0].code,
        "store.not_found"
    );
}

#[test]
fn pack_refuses_names_under_lib_that_are_not_mounts() {
    let mut c = mylib();
    c.define("(namespace mylib.lib.x)\n(def y 1)").unwrap();
    assert_eq!(
        c.pack("mylib", None, Some("1")).unwrap_err()[0].code,
        "lib.bad_mount"
    );
}

#[test]
fn pack_refuses_pending_todo() {
    let mut c = mylib();
    c.define("(namespace mylib)\n(def four (twice 2))").unwrap();
    c.update(
        "mylib.internal.dbl",
        "(namespace mylib.internal)\n(def dbl (fn (n) (string-append n \"!\")))",
    )
    .unwrap();
    assert!(!c.todo().unwrap().is_empty());
    assert_eq!(
        c.pack("mylib", None, Some("1")).unwrap_err()[0].code,
        "export.todo_pending"
    );
}
