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

fn code<T: std::fmt::Debug>(r: Result<T, Vec<alang_syntax::Diagnostic>>) -> String {
    r.unwrap_err()[0].code.clone()
}

fn installed(b: &Bundle, mount: Option<&str>) -> Codebase {
    let mut c = cb();
    c.install(b, mount, "test").unwrap();
    c
}

#[test]
fn install_keeps_every_hash_and_records_the_row() {
    let src = mylib();
    let b = src.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut c = installed(&b, None);
    let libs = c.libs().unwrap();
    assert_eq!(libs.len(), 1);
    assert_eq!(
        (
            libs[0].mount.as_str(),
            libs[0].name.as_str(),
            libs[0].version.as_str(),
            libs[0].source.as_str()
        ),
        ("lib.mylib", "mylib", "1.0.0", "test")
    );
    assert_eq!(libs[0].state, b.manifest.state);
    for (from, to) in [
        ("mylib.unbox", "lib.mylib.unbox"),
        ("mylib.twice", "lib.mylib.twice"),
        ("mylib.internal.dbl", "lib.mylib.internal.dbl"),
        ("mylib.Box", "lib.mylib.Box"),
    ] {
        assert_eq!(
            src.view(from).unwrap().item.hash,
            c.view(to).unwrap().item.hash,
            "{from}"
        );
    }
    // User code reaches it by suffix, but not its internals.
    c.define("(def main (fn () (twice (unbox (MkBox 2)))))")
        .unwrap();
    assert_eq!(code(c.define("(def bad (dbl 1))")), "resolve.private");
}

#[test]
fn install_carries_props_and_notes() {
    let mut src = mylib();
    src.define(
        "(namespace mylib)\n(spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))\n\
         (law twice-dbl (fn (n) (eq (twice n) (internal.dbl n))))",
    )
    .unwrap();
    src.note_add("mylib.twice", "doubles").unwrap();
    let b = src.pack("mylib", None, Some("1")).unwrap();
    let c = installed(&b, Some("vendor.m"));
    assert_eq!(c.libs().unwrap()[0].state, b.manifest.state);
    assert_eq!(
        src.view("mylib.twice-dbl").unwrap().item.hash,
        c.view("vendor.m.twice-dbl").unwrap().item.hash
    );
    let notes = c.all_notes().unwrap();
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].name, "vendor.m.twice");
    assert_eq!(notes[0].notes[0].text, "doubles");
}

#[test]
fn user_names_cannot_capture_library_references() {
    let b = mylib().pack("mylib", None, Some("1")).unwrap();
    let mut c = cb();
    // A root `internal.dbl` and a root `unbox` would win rule 4 in a non-isolated import.
    c.define("(namespace internal)\n(def dbl (fn (n) n))")
        .unwrap();
    c.define("(def unbox 5)").unwrap();
    c.install(&b, None, "test").unwrap();
    assert_eq!(c.libs().unwrap()[0].state, b.manifest.state);
}

#[test]
fn a_tampered_bundle_is_refused_and_leaves_nothing() {
    let mut b = mylib().pack("mylib", None, Some("1")).unwrap();
    let i = b
        .sources
        .iter()
        .position(|s| s.name == "internal.dbl")
        .unwrap();
    b.sources[i].source = "(namespace internal)\n(def dbl (fn (n) (* 3 n)))".into();
    let mut c = cb();
    let before = c.ls("").unwrap();
    let ds = c.install(&b, None, "test").unwrap_err();
    assert_eq!(ds[0].code, "lib.state_mismatch", "{ds:?}");
    assert_eq!(c.ls("").unwrap(), before);
    assert!(c.libs().unwrap().is_empty());
}

#[test]
fn a_bad_library_name_is_refused() {
    let mut b = mylib().pack("mylib", None, Some("1")).unwrap();
    b.manifest.name = "a.b".into();
    assert_eq!(code(cb().install(&b, Some("x"), "t")), "lib.bad_bundle");
}

#[test]
fn a_taken_mount_is_refused() {
    let b = mylib().pack("mylib", None, Some("1")).unwrap();
    let mut c = installed(&b, None);
    assert_eq!(code(c.install(&b, None, "t")), "lib.mount_taken");
    assert_eq!(
        code(c.install(&b, Some("lib.mylib.inner"), "t")),
        "lib.mount_taken"
    );
    assert_eq!(code(c.install(&b, Some("lib"), "t")), "lib.mount_taken");
    c.define("(namespace app.x)\n(def y 1)").unwrap();
    assert_eq!(code(c.install(&b, Some("app"), "t")), "lib.mount_taken");
    assert_eq!(code(c.install(&b, Some("a..b"), "t")), "store.invalid_name");
    c.install(&b, Some("vendor.mylib2"), "t").unwrap();
}

#[test]
fn dependencies_install_nested_and_share_groups() {
    // b: a dependency; a and c both depend on the same b.
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    let bb = dev.pack("b", None, Some("1")).unwrap();
    let mut a = cb();
    a.install(&bb, Some("a.lib.b"), "t").unwrap();
    a.define("(namespace a)\n(def top (+ 1 lib.b.base))")
        .unwrap();
    let ab = a.pack("a", None, Some("1")).unwrap();
    assert_eq!(ab.deps.len(), 1);
    assert_eq!(ab.manifest.deps[0].key, "b");
    let mut c = cb();
    let rows = c.install(&ab, None, "t").unwrap();
    let rows: Vec<&str> = rows.iter().map(|l| l.mount.as_str()).collect();
    assert_eq!(rows, ["lib.a", "lib.a.lib.b"]);
    let groups = c.group_count().unwrap();
    c.install(&ab, Some("lib.a2"), "t").unwrap();
    assert_eq!(
        c.group_count().unwrap(),
        groups,
        "the same groups are stored once"
    );
    let mounts: Vec<String> = c.libs().unwrap().into_iter().map(|l| l.mount).collect();
    assert_eq!(mounts, ["lib.a", "lib.a.lib.b", "lib.a2", "lib.a2.lib.b"]);
    // A transitive dependency is hidden from suffix search.
    assert_eq!(code(c.define("(def x base)")), "resolve.unknown_var");
    // Two versions of b coexist.
    let mut dev2 = cb();
    dev2.define("(namespace b)\n(def base 42)").unwrap();
    let bb2 = dev2.pack("b", None, Some("2")).unwrap();
    c.install(&bb2, Some("lib.b"), "t").unwrap();
    assert_ne!(
        c.view("lib.b.base").unwrap().item.hash,
        c.view("lib.a.lib.b.base").unwrap().item.hash
    );
}

#[test]
fn a_bundle_of_only_dependencies_installs() {
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    let mut a = cb();
    a.install(
        &dev.pack("b", None, Some("1")).unwrap(),
        Some("a.lib.b"),
        "t",
    )
    .unwrap();
    let ab = a.pack("a", None, Some("1")).unwrap();
    assert!(ab.sources.is_empty());
    let c = installed(&ab, None);
    let mounts: Vec<String> = c.libs().unwrap().into_iter().map(|l| l.mount).collect();
    assert_eq!(mounts, ["lib.a", "lib.a.lib.b"]);
    assert_eq!(c.libs().unwrap()[0].state, ab.manifest.state);
}

#[test]
fn a_bundle_whose_deps_do_not_match_its_manifest_is_bad() {
    let mut a = cb();
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    a.install(
        &dev.pack("b", None, Some("1")).unwrap(),
        Some("a.lib.b"),
        "t",
    )
    .unwrap();
    a.define("(namespace a)\n(def top lib.b.base)").unwrap();
    let ab = a.pack("a", None, Some("1")).unwrap();
    let mut missing = ab.clone();
    missing.deps.clear();
    assert_eq!(code(cb().install(&missing, None, "t")), "lib.bad_bundle");
    let mut wrong = ab.clone();
    wrong.manifest.deps[0].version = "9".into();
    assert_eq!(code(cb().install(&wrong, None, "t")), "lib.bad_bundle");
}
