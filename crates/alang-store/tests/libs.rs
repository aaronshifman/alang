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

/// A bundle's note sets are in (kind, name) order, as its sources are and as reading a bundle
/// back from its tree gives them: an effect's notes come after the terms'.
#[test]
fn pack_orders_note_sets_by_kind_then_name() {
    let mut c = mylib();
    c.define("(namespace mylib)\n(effect Walk (step : (-> Unit)))")
        .unwrap();
    for n in ["mylib.Walk", "mylib.twice", "mylib.Box"] {
        c.note_add(n, "a note").unwrap();
    }
    let b = c.pack("mylib", None, Some("1")).unwrap();
    let got: Vec<(Kind, &str)> = b.notes.iter().map(|s| (s.kind, s.name.as_str())).collect();
    assert_eq!(
        got,
        [
            (Kind::Data, "Box"),
            (Kind::Term, "twice"),
            (Kind::Effect, "Walk")
        ]
    );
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
    let mut c = installed(&b, Some("vendor.m"));
    assert_eq!(c.libs().unwrap()[0].state, b.manifest.state);
    assert_eq!(
        src.view("mylib.twice-dbl").unwrap().item.hash,
        c.view("vendor.m.twice-dbl").unwrap().item.hash
    );
    let notes = c.notes("vendor.m.twice").unwrap();
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].text, "doubles");
    // Export leaves library names out of the per-name files and notes (plan D16): specs, laws
    // and notes included.
    c.define("(def mine (vendor.m.twice 1))").unwrap();
    c.note_add("mine", "user").unwrap();
    let names: Vec<String> = c.sources().unwrap().into_iter().map(|s| s.name).collect();
    assert_eq!(names, ["mine"]);
    let notes: Vec<String> = c.all_notes().unwrap().into_iter().map(|s| s.name).collect();
    assert_eq!(notes, ["mine"]);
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
    c.define("(def keep 1)").unwrap();
    c.note_add("keep", "mine").unwrap();
    let before = (
        c.ls("").unwrap(),
        c.group_count().unwrap(),
        c.all_notes().unwrap(),
    );
    let ds = c.install(&b, None, "test").unwrap_err();
    assert_eq!(ds[0].code, "lib.state_mismatch", "{ds:?}");
    // The message names both states: the manifest's and the contents'.
    let mut tampered = cb();
    tampered
        .define("(namespace mylib.internal)\n(def dbl (fn (n) (* 3 n)))")
        .unwrap();
    tampered.define(MYLIB).unwrap();
    let actual = tampered.state_hash("mylib").unwrap();
    assert!(
        ds[0].message.contains(&b.manifest.state.to_string()),
        "{}",
        ds[0].message
    );
    assert!(
        ds[0].message.contains(&actual.to_string()),
        "{}",
        ds[0].message
    );
    let after = (
        c.ls("").unwrap(),
        c.group_count().unwrap(),
        c.all_notes().unwrap(),
    );
    assert_eq!(after, before);
    assert!(c.libs().unwrap().is_empty());
}

/// A bundle `a` (with a note) depending on `b`, both packed.
fn a_on_b() -> Bundle {
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    let mut a = cb();
    a.install(
        &dev.pack("b", None, Some("1")).unwrap(),
        Some("a.lib.b"),
        "t",
    )
    .unwrap();
    a.define("(namespace a)\n(def top (+ 1 lib.b.base))")
        .unwrap();
    a.note_add("a.top", "the top").unwrap();
    a.pack("a", None, Some("1")).unwrap()
}

#[test]
fn a_failure_after_the_dependencies_installed_undoes_them_too() {
    let before = |c: &Codebase| {
        (
            c.ls("").unwrap(),
            c.group_count().unwrap(),
            c.all_notes().unwrap(),
            c.libs().unwrap(),
        )
    };
    // The outer bundle is tampered: its dependency installs, then it fails.
    let mut outer = a_on_b();
    outer.sources[0].source = "(def top (+ 2 lib.b.base))".into();
    // The dependency is tampered, in its state and the manifest entry alike: it fails first.
    let mut inner = a_on_b();
    inner.deps[0].1.sources[0].source = "(def base 40)".into();
    for (b, code) in [(outer, "lib.state_mismatch"), (inner, "lib.state_mismatch")] {
        let mut c = cb();
        let was = before(&c);
        let ds = c.install(&b, None, "t").unwrap_err();
        assert_eq!(ds[0].code, code, "{ds:?}");
        assert_eq!(before(&c), was);
        assert!(c.view("lib.a.lib.b.base").is_err());
    }
}

#[test]
fn a_bundle_cannot_add_to_its_dependencies() {
    let ab = a_on_b();
    for extra in [
        "(law lib.b.extra (fn (n) (eq n n)))",
        "(namespace lib.b)\n(law extra (fn (n) (eq n n)))",
        "(spec lib.b.base : Int (prop fine (fn () true)))",
        "(refines lib.b.agrees top top)",
    ] {
        let mut b = ab.clone();
        b.sources.push(Source {
            kind: Kind::Law,
            name: "extra".into(),
            source: extra.into(),
        });
        let mut c = cb();
        let ds = c.install(&b, None, "t").unwrap_err();
        assert_eq!(ds[0].code, "lib.bad_bundle", "{extra}: {ds:?}");
        assert!(ds[0].message.contains("under `lib.`"), "{extra}: {ds:?}");
        assert!(c.libs().unwrap().is_empty());
    }
    let mut b = ab.clone();
    b.notes[0].name = "lib.b.base".into();
    let ds = cb().install(&b, None, "t").unwrap_err();
    assert_eq!(ds[0].code, "lib.bad_bundle", "{ds:?}");
    assert!(ds[0].message.contains("notes on `lib.b.base`"), "{ds:?}");
}

#[test]
fn a_bundle_binder_ending_in_a_built_in_name_is_refused() {
    let mut b = mylib().pack("mylib", None, Some("1")).unwrap();
    b.sources.push(Source {
        kind: Kind::Data,
        name: "Task".into(),
        source: "(data Task (MkTask Int))".into(),
    });
    assert_eq!(code(cb().install(&b, None, "t")), "resolve.reserved_name");
}

#[test]
fn dependency_keys_may_be_listed_in_any_order() {
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    dev.define("(namespace d)\n(def other 2)").unwrap();
    let mut a = cb();
    a.install(
        &dev.pack("b", None, Some("1")).unwrap(),
        Some("a.lib.b"),
        "t",
    )
    .unwrap();
    a.install(
        &dev.pack("d", None, Some("1")).unwrap(),
        Some("a.lib.d"),
        "t",
    )
    .unwrap();
    a.define("(namespace a)\n(def top (+ lib.d.other lib.b.base))")
        .unwrap();
    let mut b = a.pack("a", None, Some("1")).unwrap();
    b.manifest.deps.reverse();
    b.deps.reverse();
    installed(&b, None);
    b.deps.reverse();
    installed(&b, None);
}

#[test]
fn a_library_with_a_refines_installs_and_verifies() {
    let mut src = cb();
    src.define(
        "(namespace sorts)\n(data (List a) (Nil) (Cons a (List a)))\n\
         (def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))\n\
           ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))\n\
         (def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))\n\
         (def fsort (fn (xs) (isort xs)))\n\
         (refines agree fsort isort)",
    )
    .unwrap();
    let b = src.pack("sorts", None, Some("1")).unwrap();
    let law = b.sources.iter().find(|s| s.kind == Kind::Law).unwrap();
    assert_eq!(law.name, "agree");
    assert_eq!(law.source, "(refines agree fsort isort)");
    let c = installed(&b, None);
    assert_eq!(c.libs().unwrap()[0].state, b.manifest.state);
    let item = c.view("lib.sorts.agree").unwrap().item;
    assert_eq!(item.kind, Kind::Law);
    assert_eq!(item.hash, src.view("sorts.agree").unwrap().item.hash);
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

#[test]
fn a_bundle_cannot_reach_user_names() {
    // A crafted bundle: `f` refers to `userfoo`, outside the bundle, with the state it would
    // have if that reference bound to the image's root `userfoo`.
    let mut dev = cb();
    dev.define("(def userfoo 1)").unwrap();
    dev.define("(namespace m)\n(def f userfoo)").unwrap();
    let mut b = mylib().pack("mylib", None, Some("1")).unwrap();
    b.manifest.name = "m".into();
    b.sources = vec![Source {
        kind: Kind::Term,
        name: "f".into(),
        source: "(def f userfoo)".into(),
    }];
    b.notes.clear();
    b.manifest.state = dev.state_hash("m").unwrap();
    let mut c = cb();
    c.define("(def userfoo 1)").unwrap();
    let ds = c.install(&b, None, "t").unwrap_err();
    assert!(c.libs().unwrap().is_empty());
    assert_eq!(ds[0].code, "lib.bad_bundle", "{ds:?}");
    assert!(ds[0].message.contains("`userfoo`"), "{ds:?}");
    assert!(ds[0].message.contains("`f`"), "{ds:?}");
}

#[test]
fn mounted_names_are_read_only_until_unmounted() {
    let b = mylib().pack("mylib", None, Some("1")).unwrap();
    let mut c = installed(&b, None);
    c.define("(namespace other)\n(def o 1)").unwrap();
    let one = |d: alang_syntax::Diagnostic| vec![d];
    assert_eq!(
        code(c.define("(namespace lib.mylib)\n(def extra 1)")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.update("lib.mylib.unbox", "(def unbox (fn (b) 0))")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename(Kind::Term, "lib.mylib.twice", "lib.mylib.thrice")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename(Kind::Term, "lib.mylib.twice", "twice")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename(Kind::Term, "other.o", "lib.mylib.o")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename_namespace("lib.mylib", "lib.other")),
        "lib.read_only"
    );
    assert_eq!(code(c.rename_namespace("lib", "vendor")), "lib.read_only");
    assert_eq!(
        code(c.rename_namespace("lib.mylib.internal", "inner")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename_namespace("other", "lib.mylib.other")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.note_add("lib.mylib.twice", "x").map_err(one)),
        "lib.read_only"
    );
    assert_eq!(
        code(c.note_edit("lib.mylib.twice", 1, "x").map_err(one)),
        "lib.read_only"
    );
    assert_eq!(
        code(c.note_delete("lib.mylib.twice", 1).map_err(one)),
        "lib.read_only"
    );
    assert_eq!(
        code(c.lock("lib.mylib.twice").map_err(one)),
        "lib.read_only"
    );
    assert_eq!(
        code(c.unlock("lib.mylib.twice").map_err(one)),
        "lib.read_only"
    );
    // A user spec, law or refines named under the mount is refused too.
    assert_eq!(
        code(c.define("(spec lib.mylib.twice : (-> Int Int) (prop p (fn (n) true)))")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.define("(namespace lib.mylib)\n(law l (fn (n) (eq (twice n) (twice n))))")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.define("(namespace lib.mylib)\n(refines r twice twice)")),
        "lib.read_only"
    );
    // A user law about library code, named outside the mount, is fine.
    c.define("(law twice-even (fn (n) (eq (% (lib.mylib.twice n) 2) 0)))")
        .unwrap();
    // Nothing was written by the refusals.
    assert!(c.notes("lib.mylib.twice").unwrap().is_empty());
    assert!(c.locks().unwrap().is_empty());

    c.unmount("lib.mylib").unwrap();
    assert!(c.libs().unwrap().is_empty());
    // The names stay, now editable.
    c.update("lib.mylib.unbox", "(def unbox (fn (b) 0))")
        .unwrap();
    c.note_add("lib.mylib.twice", "mine now").unwrap();
    assert_eq!(c.unmount("lib.mylib").unwrap_err().code, "lib.not_found");
}

#[test]
fn only_a_top_level_mount_can_be_unmounted() {
    let mut c = installed(&a_on_b(), None);
    let mounts: Vec<String> = c.libs().unwrap().into_iter().map(|l| l.mount).collect();
    assert_eq!(mounts, vec!["lib.a", "lib.a.lib.b"]);
    let d = c.unmount("lib.a.lib.b").unwrap_err();
    assert_eq!(d.code, "lib.read_only", "{d:?}");
    assert!(d.message.contains("`lib.a`"), "{d:?}");
    assert_eq!(c.libs().unwrap().len(), 2);
    assert_eq!(c.unmount("lib.nope").unwrap_err().code, "lib.not_found");
    // Unmounting the top one releases the nested one too.
    c.unmount("lib.a").unwrap();
    assert!(c.libs().unwrap().is_empty());
    c.update("lib.a.lib.b.base", "(def base 1)").unwrap();
}

/// A library `sp` with a spec on `f`; `dev` still holds it, with `sp.f` locked.
fn spec_lib() -> (Codebase, Bundle) {
    let mut dev = cb();
    dev.define(
        "(namespace sp)\n(def f (fn (n) (+ n n)))\n\
         (spec f : (-> Int Int) (prop even (fn (n) (eq (% (f n) 2) 0))))",
    )
    .unwrap();
    let b = dev.pack("sp", None, Some("1")).unwrap();
    dev.lock("sp.f").unwrap();
    (dev, b)
}

#[test]
fn library_spec_rows_cannot_be_locked_or_restored_locked() {
    let (mut dev, b) = spec_lib();
    let at = dev.lock("sp.f/even").unwrap()[0].at;
    let mut c = installed(&b, None);
    assert_eq!(c.lock("lib.sp.f").unwrap_err().code, "lib.read_only");
    assert_eq!(c.lock("lib.sp.f/even").unwrap_err().code, "lib.read_only");
    assert_eq!(c.unlock("lib.sp.f").unwrap_err().code, "lib.read_only");
    let d = c
        .restore_lock(Kind::Spec, "lib.sp.f/even", at, "2026-01-01T00:00:00Z", "x")
        .unwrap_err();
    assert_eq!(d.code, "lib.read_only", "{d:?}");
    assert!(c.locks().unwrap().is_empty());
}

#[test]
fn refusals_leave_every_name_and_hash_as_it_was() {
    let b = mylib().pack("mylib", None, Some("1")).unwrap();
    let mut c = installed(&b, None);
    let before = c.ls("").unwrap();
    // One fine form and one under the mount: the whole batch is refused.
    assert_eq!(
        code(c.define_batches(&["(def fine 1)", "(namespace lib.mylib)\n(def extra 1)"])),
        "lib.read_only"
    );
    assert_eq!(
        code(c.define("(def fine 1)\n(def lib.mylib.extra 2)")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.update("lib.mylib.twice", "(def twice (fn (n) n))")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.rename(Kind::Data, "lib.mylib.Box", "Box")),
        "lib.read_only"
    );
    assert_eq!(code(c.rename_namespace("lib.mylib", "m")), "lib.read_only");
    assert_eq!(c.ls("").unwrap(), before);
    assert!(c.ls("fine").unwrap().is_empty());
}

#[test]
fn names_under_a_nested_mount_are_read_only() {
    let mut c = installed(&a_on_b(), None);
    assert_eq!(
        code(c.update("lib.a.lib.b.base", "(def base 1)")),
        "lib.read_only"
    );
    assert_eq!(
        code(c.define("(namespace lib.a.lib.b)\n(def more 1)")),
        "lib.read_only"
    );
}

#[test]
fn a_name_equal_to_a_mount_is_not_under_it() {
    // A mount covers the names *under* it (`lib.mylib.x`), not a name spelled like the mount
    // itself: `lib.mylib` is an ordinary root-level name, so install accepts the mount and the
    // name stays editable, before and after.
    let b = mylib().pack("mylib", None, Some("1")).unwrap();
    let mut c = cb();
    c.define("(def lib.mylib 1)").unwrap();
    c.install(&b, None, "t").unwrap();
    c.update("lib.mylib", "(def lib.mylib 2)").unwrap();
    let mut d = installed(&b, None);
    d.define("(def lib.mylib 1)").unwrap();
    d.update("lib.mylib", "(def lib.mylib 2)").unwrap();
    d.note_add("lib.mylib", "not in the library").unwrap();
}

/// `mylib` with `dbl`'s body `body_dbl`, extra forms `extra` in `mylib`, a law over `twice`, packed
/// at `version`.
fn lib_v(body_dbl: &str, extra: &str, version: &str) -> Bundle {
    let mut c = cb();
    c.define(&format!(
        "(namespace mylib.internal)\n(def dbl (fn (n) {body_dbl}))"
    ))
    .unwrap();
    c.define(&format!(
        "(namespace mylib)\n(data Box (MkBox Int))\n(def unbox (fn (b) (match b ((MkBox n) n))))\n\
         (def twice (fn (n) (internal.dbl n)))\n\
         (law twice-dbl (fn (n) (eq (twice n) (internal.dbl n)))){extra}"
    ))
    .unwrap();
    c.pack("mylib", None, Some(version)).unwrap()
}

fn user() -> Codebase {
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    c.define("(def quad (fn (n) (twice (twice n))))\n(def boxed (unbox (MkBox 3)))")
        .unwrap();
    c
}

#[test]
fn a_compatible_upgrade_moves_dependents() {
    let mut c = user();
    let old = c.view("quad").unwrap().item.hash;
    let u = c
        .upgrade(
            "lib.mylib",
            &lib_v("(+ n n)", "\n(def fresh 1)", "2"),
            "test",
            false,
        )
        .unwrap();
    let changed: Vec<(Kind, &str)> = u
        .changed
        .iter()
        .map(|x| (x.kind, x.name.as_str()))
        .collect();
    assert_eq!(
        changed,
        [
            (Kind::Term, "lib.mylib.internal.dbl"),
            (Kind::Term, "lib.mylib.twice"),
            (Kind::Law, "lib.mylib.twice-dbl")
        ]
    );
    let twice = &u.changed[1];
    assert_eq!(
        (twice.old_type.as_str(), twice.new_type.as_str()),
        ("(-> Int Int)", "(-> Int Int)")
    );
    assert_eq!(u.added, [(Kind::Term, "lib.mylib.fresh".to_string())]);
    assert!(u.removed.is_empty());
    let moved: Vec<&str> = u.moved.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(moved, ["quad"]);
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    assert_ne!(c.view("quad").unwrap().item.hash, old);
    let row = &c.libs().unwrap()[0];
    assert_eq!(
        (row.version.as_str(), row.state),
        ("2", c.state_hash("lib.mylib").unwrap())
    );
    // The library stays read-only.
    assert_eq!(
        code(c.update("lib.mylib.fresh", "(def fresh 2)").map(drop)),
        "lib.read_only"
    );
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn an_incompatible_change_and_a_removal_go_to_todo() {
    let mut c = user();
    let boxed = c.view("boxed").unwrap().item.hash;
    let unbox = c.view("lib.mylib.unbox").unwrap().item.hash;
    // `twice` now returns a Bool; `unbox` and the law are gone.
    let mut dev = cb();
    dev.define("(namespace mylib)\n(data Box (MkBox Int))\n(def twice (fn (n) (< 0 n)))")
        .unwrap();
    let v2 = dev.pack("mylib", None, Some("2")).unwrap();
    let u = c.upgrade("lib.mylib", &v2, "test", false).unwrap();
    let twice = u
        .changed
        .iter()
        .find(|x| x.name == "lib.mylib.twice")
        .unwrap();
    assert_eq!(
        (twice.old_type.as_str(), twice.new_type.as_str()),
        ("(-> Int Int)", "(-> Int Bool)")
    );
    let reason = |n: &str| {
        u.todo
            .iter()
            .find(|t| t.name == n)
            .map(|t| t.reason.clone())
            .unwrap_or_default()
    };
    assert!(reason("quad").starts_with("lib.upgraded: "), "{:?}", u.todo);
    assert_eq!(
        reason("boxed"),
        "lib.removed: term `lib.mylib.unbox` was removed from `lib.mylib`"
    );
    let removed: Vec<(Kind, &str)> = u.removed.iter().map(|(k, n)| (*k, n.as_str())).collect();
    assert_eq!(
        removed,
        [
            (Kind::Term, "lib.mylib.internal.dbl"),
            (Kind::Term, "lib.mylib.unbox"),
            (Kind::Law, "lib.mylib.twice-dbl")
        ]
    );
    // The removed member still loads and checks where it is used, and the todo rows are stored.
    assert_eq!(c.view("boxed").unwrap().item.hash, boxed);
    assert!(c.view("lib.mylib.unbox").is_err());
    assert_eq!(c.term_group(&unbox).unwrap().len(), 1);
    let cx = c.eval_context().unwrap();
    let d = alang_types::check_expr(cx.env(), &alang_syntax::parse_expr("boxed").unwrap()).unwrap();
    cx.convert(&d).unwrap();
    let stored: Vec<(String, String)> = c
        .todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.name, t.reason))
        .collect();
    assert!(
        stored.contains(&("boxed".to_string(), reason("boxed"))),
        "{stored:?}"
    );
    assert!(
        stored.contains(&("quad".to_string(), reason("quad"))),
        "{stored:?}"
    );
    assert_eq!(stored.len(), 2, "{stored:?}");
}

#[test]
fn a_dry_run_changes_nothing() {
    let mut c = user();
    let before = (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap());
    let u = c
        .upgrade("lib.mylib", &lib_v("(+ n n)", "", "2"), "test", true)
        .unwrap();
    assert!(!u.changed.is_empty());
    assert_eq!(u.moved.len(), 1);
    assert_eq!(
        (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap()),
        before
    );
    // And the real one reports the same.
    let real = c
        .upgrade("lib.mylib", &lib_v("(+ n n)", "", "2"), "test", false)
        .unwrap();
    assert_eq!(real, u);
}

/// The moves an upgrade reports come in the order of the library names it changed, so a dry
/// run and the real one agree (they once followed a HashMap's order, which differs per map).
#[test]
fn an_upgrades_moves_come_in_a_stable_order() {
    let lib = |k: &str| {
        let mut d = cb();
        // Distinct bodies, so each name is its own member with its own dependents.
        let defs: String = ["a", "b", "c", "d", "e", "f"]
            .iter()
            .enumerate()
            .map(|(i, n)| format!("(def {n} (fn (x) (+ x {k}{i})))\n"))
            .collect();
        d.define(&format!("(namespace six)\n{defs}")).unwrap();
        d.pack("six", None, Some(k)).unwrap()
    };
    let mut c = cb();
    c.install(&lib("1"), None, "t").unwrap();
    // Users named against the library's order, one per library name.
    for (u, n) in [
        ("u6", "a"),
        ("u5", "b"),
        ("u4", "c"),
        ("u3", "d"),
        ("u2", "e"),
        ("u1", "f"),
    ] {
        c.define(&format!("(def {u} (fn (x) (lib.six.{n} x)))"))
            .unwrap();
    }
    let dry = c.upgrade("lib.six", &lib("2"), "t", true).unwrap();
    let real = c.upgrade("lib.six", &lib("2"), "t", false).unwrap();
    assert_eq!(real, dry);
    let names: Vec<&str> = real.moved.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(
        names,
        ["u6", "u5", "u4", "u3", "u2", "u1"],
        "{:?}",
        real.moved
    );
}

#[test]
fn upgrading_to_the_same_state_is_a_no_op() {
    let mut c = user();
    let before = (c.ls("").unwrap(), c.libs().unwrap());
    let u = c
        .upgrade("lib.mylib", &lib_v("(* 2 n)", "", "1"), "test", false)
        .unwrap();
    assert_eq!(u, Upgrade::default());
    assert_eq!((c.ls("").unwrap(), c.libs().unwrap()), before);
}

#[test]
fn only_a_top_level_mount_can_be_upgraded() {
    let mut c = cb();
    let b = lib_v("(* 2 n)", "", "1");
    assert_eq!(
        code(c.upgrade("lib.mylib", &b, "t", false)),
        "lib.not_found"
    );
    let mut dev = cb();
    dev.install(&b, Some("app.lib.mylib"), "t").unwrap();
    dev.define("(namespace app)\n(def x (lib.mylib.twice 1))")
        .unwrap();
    c.install(&dev.pack("app", None, Some("1")).unwrap(), None, "t")
        .unwrap();
    assert_eq!(
        code(c.upgrade("lib.app.lib.mylib", &b, "t", false)),
        "lib.read_only"
    );
}

/// `b` packs a library `b` whose `base` is `base`; `mk` packs `name` using it at `name.lib.b`.
fn b_at(base: &str, version: &str) -> Bundle {
    let mut devb = cb();
    devb.define(&format!(
        "(namespace b)\n(def base {base})\n(def inc (fn (x) (+ x base)))"
    ))
    .unwrap();
    devb.pack("b", None, Some(version)).unwrap()
}

fn on_b(name: &str, b: &Bundle) -> Bundle {
    let mut d = cb();
    d.install(b, Some(&format!("{name}.lib.b")), "t").unwrap();
    d.define(&format!("(namespace {name})\n(def top (lib.b.inc 1))"))
        .unwrap();
    d.pack(name, None, Some("1")).unwrap()
}

#[test]
fn an_upgrade_never_moves_another_mounts_shared_code() {
    // lib.a and lib.c both bundle b@1 (shared groups); upgrading lib.a's b must leave lib.c's.
    let b1 = b_at("41", "1");
    let mut c = cb();
    c.install(&on_b("a", &b1), None, "t").unwrap();
    c.install(&on_b("c", &b1), None, "t").unwrap();
    assert_eq!(
        c.view("lib.c.lib.b.inc").unwrap().item.hash,
        c.view("lib.a.lib.b.inc").unwrap().item.hash
    );
    let c_inc = c.view("lib.c.lib.b.inc").unwrap().item.hash;
    let c_top = c.view("lib.c.top").unwrap().item.hash;
    let u = c
        .upgrade("lib.a", &on_b("a", &b_at("0", "2")), "t", false)
        .unwrap();
    assert!(u.moved.is_empty() && u.todo.is_empty(), "{u:?}");
    assert_eq!(c.view("lib.c.lib.b.inc").unwrap().item.hash, c_inc);
    assert_eq!(c.view("lib.c.top").unwrap().item.hash, c_top);
    assert_ne!(c.view("lib.a.lib.b.inc").unwrap().item.hash, c_inc);
    for l in c.libs().unwrap() {
        assert_eq!(l.state, c.state_hash(&l.mount).unwrap(), "{}", l.mount);
    }
    assert_eq!(
        c.libs()
            .unwrap()
            .iter()
            .find(|l| l.mount == "lib.a.lib.b")
            .unwrap()
            .version,
        "2"
    );
    // A dependency at a new state alone is an upgrade, though the top state is the same.
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_user_update_never_moves_or_flags_mounted_code() {
    let shared = || {
        let mut c = installed(&b_at("41", "1"), None);
        // The user's own copies share their groups with the library's.
        c.define("(def base 41)\n(def inc (fn (x) (+ x base)))")
            .unwrap();
        let lib_inc = c.view("lib.b.inc").unwrap().item.hash;
        assert_eq!(c.view("inc").unwrap().item.hash, lib_inc);
        (c, lib_inc)
    };
    let (mut c, lib_inc) = shared();
    let u = c.update("base", "(def base 0)").unwrap();
    let moved: Vec<&str> = u.moved.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(moved, ["base", "inc"]);
    assert_eq!(c.view("lib.b.inc").unwrap().item.hash, lib_inc);
    let (mut c, lib_inc) = shared();
    let u = c.update("base", "(def base true)").unwrap();
    let todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(todo, ["inc"]);
    let stored: Vec<String> = c.todo().unwrap().into_iter().map(|t| t.name).collect();
    assert_eq!(stored, ["inc"]);
    assert_eq!(c.view("lib.b.inc").unwrap().item.hash, lib_inc);
    assert_eq!(c.libs().unwrap()[0].state, c.state_hash("lib.b").unwrap());
}

#[test]
fn a_locked_user_law_over_library_code_drifts_after_an_upgrade() {
    let mut c = user();
    c.define("(law twice-even (fn (n) (eq (% (twice n) 2) 0)))")
        .unwrap();
    c.lock("twice-even").unwrap();
    c.upgrade("lib.mylib", &lib_v("(+ n n)", "", "2"), "test", false)
        .unwrap();
    assert_eq!(
        c.lock_state(Kind::Law, "twice-even").unwrap(),
        Some(LockState::Drifted)
    );
    let drift: Vec<String> = c
        .todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.reason.starts_with("spec.locked_drift"))
        .map(|t| t.name)
        .collect();
    assert_eq!(drift, ["twice-even"]);
}

#[test]
fn an_upgrade_replaces_the_librarys_notes() {
    let mut dev = cb();
    dev.define(MYLIB_INTERNAL).unwrap();
    dev.define(MYLIB).unwrap();
    dev.note_add("mylib.twice", "old note").unwrap();
    dev.note_add("mylib.unbox", "goes away").unwrap();
    let mut c = installed(&dev.pack("mylib", None, Some("1")).unwrap(), None);
    dev.note_delete("mylib.unbox", 1).unwrap();
    dev.note_add("mylib.twice", "new note").unwrap();
    dev.update("mylib.internal.dbl", "(def dbl (fn (n) (+ n n)))")
        .unwrap();
    c.upgrade(
        "lib.mylib",
        &dev.pack("mylib", None, Some("2")).unwrap(),
        "t",
        false,
    )
    .unwrap();
    let texts =
        |n: &str| -> Vec<String> { c.notes(n).unwrap().into_iter().map(|n| n.text).collect() };
    assert_eq!(texts("lib.mylib.twice"), ["old note", "new note"]);
    assert!(texts("lib.mylib.unbox").is_empty());
}

/// v1 with `twice` returning a Bool (an incompatible change); everything else as `lib_v` but the
/// law, which no longer checks.
fn lib_bool() -> Bundle {
    let mut dev = cb();
    dev.define("(namespace mylib.internal)\n(def dbl (fn (n) (* 2 n)))")
        .unwrap();
    dev.define(
        "(namespace mylib)\n(data Box (MkBox Int))\n(def unbox (fn (b) (match b ((MkBox n) n))))\n\
         (def twice (fn (n) (< 0 n)))",
    )
    .unwrap();
    dev.pack("mylib", None, Some("2")).unwrap()
}

#[test]
fn reverting_an_upgrade_clears_the_todo_it_caused() {
    let mut c = user();
    let quad = c.view("quad").unwrap().item.hash;
    let u = c.upgrade("lib.mylib", &lib_bool(), "t", false).unwrap();
    let todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(todo, ["quad"]);
    let u = c
        .upgrade("lib.mylib", &lib_v("(* 2 n)", "", "1"), "t", false)
        .unwrap();
    assert!(u.todo.is_empty(), "{u:?}");
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    assert_eq!(c.view("quad").unwrap().item.hash, quad);
    assert_eq!(c.libs().unwrap()[0].version, "1");
}

/// `mylib` at version 2, without `unbox`.
fn lib_without_unbox() -> Bundle {
    let mut dev = cb();
    dev.define("(namespace mylib.internal)\n(def dbl (fn (n) (* 2 n)))")
        .unwrap();
    dev.define(
        "(namespace mylib)\n(data Box (MkBox Int))\n(def twice (fn (n) (internal.dbl n)))\n\
         (law twice-dbl (fn (n) (eq (twice n) (internal.dbl n))))",
    )
    .unwrap();
    dev.pack("mylib", None, Some("2")).unwrap()
}

/// `mylib` at `version`, with `unbox` defined as `unbox_def`.
fn lib_with_unbox(unbox_def: &str, version: &str) -> Bundle {
    let mut dev = cb();
    dev.define("(namespace mylib.internal)\n(def dbl (fn (n) (* 2 n)))")
        .unwrap();
    dev.define(&format!(
        "(namespace mylib)\n(data Box (MkBox Int))\n{unbox_def}\n\
         (def twice (fn (n) (internal.dbl n)))\n\
         (law twice-dbl (fn (n) (eq (twice n) (internal.dbl n))))"
    ))
    .unwrap();
    dev.pack("mylib", None, Some(version)).unwrap()
}

#[test]
fn reverting_a_removal_clears_its_lib_removed_todo() {
    let mut c = user();
    let boxed = c.view("boxed").unwrap().item.hash;
    let u = c
        .upgrade("lib.mylib", &lib_without_unbox(), "t", false)
        .unwrap();
    let todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(todo, ["boxed"]);
    assert!(u.cleared.is_empty(), "{u:?}");
    // `unbox` comes back as the same member.
    let u = c
        .upgrade("lib.mylib", &lib_v("(* 2 n)", "", "1"), "t", false)
        .unwrap();
    assert!(u.todo.is_empty(), "{u:?}");
    assert!(u.moved.is_empty(), "{u:?}");
    assert_eq!(u.cleared, vec![(Kind::Term, "boxed".to_string())]);
    assert!(c.todo().unwrap().iter().all(|t| t.name != "boxed"));
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    assert_eq!(c.view("boxed").unwrap().item.hash, boxed);
}

#[test]
fn installing_again_after_a_forced_remove_clears_its_removal_entries() {
    let mut c = user();
    let r = c.remove_lib("lib.mylib", true).unwrap();
    assert!(r.todo.iter().any(|t| t.name == "quad"));
    let i = c
        .install_report(&lib_v("(* 2 n)", "", "1"), None, "t")
        .unwrap();
    assert_eq!(
        i.cleared,
        vec![
            (Kind::Term, "boxed".to_string()),
            (Kind::Term, "quad".to_string())
        ]
    );
    assert!(i.todo.is_empty(), "{i:?}");
    assert!(c.todo().unwrap().is_empty());
    // `quad` points at the reinstalled member again.
    assert!(c.view("quad").is_ok());
}

#[test]
fn a_dry_run_of_a_reverted_removal_changes_nothing() {
    let mut c = user();
    c.upgrade("lib.mylib", &lib_without_unbox(), "t", false)
        .unwrap();
    let before = c.todo().unwrap();
    let u = c
        .upgrade("lib.mylib", &lib_v("(* 2 n)", "", "1"), "t", true)
        .unwrap();
    // The dry run reports what it would clear.
    assert_eq!(u.cleared, vec![(Kind::Term, "boxed".to_string())]);
    assert_eq!(c.todo().unwrap(), before);
}

/// `c` with `mylib` at `lib.mylib` and `lib.other`, `ua` and `ub` using each one's `unbox`
/// (`ub` through `ub_body`), and `unbox` removed from both.
fn two_mounts(ub_body: &str) -> Codebase {
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    c.install(&lib_v("(* 2 n)", "", "1"), Some("lib.other"), "t")
        .unwrap();
    c.define(&format!(
        "(def ua (lib.mylib.unbox (lib.mylib.MkBox 3)))\n(def ub {ub_body})"
    ))
    .unwrap();
    for mount in ["lib.mylib", "lib.other"] {
        c.upgrade(mount, &lib_without_unbox(), "t", false).unwrap();
    }
    c
}

fn stored_todo(c: &Codebase) -> Vec<(String, String)> {
    c.todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.name, t.reason))
        .collect()
}

#[test]
fn a_reverted_removal_leaves_another_mounts_users_alone() {
    let other = (
        "ub".to_string(),
        "lib.removed: term `lib.other.unbox` was removed from `lib.other`".to_string(),
    );
    // `ub` shares no group with `ua`, and when it does (the same code under another mount).
    for ub in [
        "(+ 0 (lib.other.unbox (lib.other.MkBox 3)))",
        "(lib.other.unbox (lib.other.MkBox 3))",
    ] {
        for dry_run in [true, false] {
            let mut c = two_mounts(ub);
            let u = c
                .upgrade("lib.mylib", &lib_v("(* 2 n)", "", "1"), "t", dry_run)
                .unwrap();
            assert!(u.todo.is_empty(), "{ub}: {u:?}");
            if !dry_run {
                assert_eq!(stored_todo(&c), std::slice::from_ref(&other), "{ub}");
            }
        }
    }
}

#[test]
fn a_user_of_a_name_still_removed_keeps_its_reason() {
    // `both` uses `unbox` and `twice`; both go, only `unbox` comes back.
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    c.define("(def both (twice (unbox (MkBox 3))))").unwrap();
    let mut dev = cb();
    dev.define("(namespace mylib)\n(data Box (MkBox Int))")
        .unwrap();
    c.upgrade(
        "lib.mylib",
        &dev.pack("mylib", None, Some("2")).unwrap(),
        "t",
        false,
    )
    .unwrap();
    let before = stored_todo(&c);
    assert_eq!(before.len(), 1, "{before:?}");
    assert!(before[0].1.starts_with("lib.removed: "), "{before:?}");
    let mut dev = cb();
    dev.define(
        "(namespace mylib)\n(data Box (MkBox Int))\n(def unbox (fn (b) (match b ((MkBox n) n))))",
    )
    .unwrap();
    c.upgrade(
        "lib.mylib",
        &dev.pack("mylib", None, Some("3")).unwrap(),
        "t",
        false,
    )
    .unwrap();
    let after = stored_todo(&c);
    assert_eq!(after.len(), 1, "{after:?}");
    assert!(after[0].1.starts_with("lib.removed: "), "{after:?}");
}

#[test]
fn a_reaffirmed_user_still_naming_a_removed_name_gets_a_fresh_reason() {
    // `pinned` uses the library's `unbox` and an assumed `down`. `unbox` goes, then `down`
    // changes: the claim is stale, and `pinned`, re-checked, gets the staleness's
    // `type.effect_mismatch`, not a `lib.*` reason. A `lib.removed` reason is kept instead
    // (`a_user_of_a_name_still_removed_keeps_its_reason`).
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    c.define(
        "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (assume-total down)\n\
         (def apply-pure : (-> (-> Int (! [] Int)) Int Int) (fn (f n) (f n)))\n\
         (def pinned (fn (n) (+ (apply-pure down n) (unbox (MkBox 1)))))",
    )
    .unwrap();
    c.upgrade("lib.mylib", &lib_without_unbox(), "t", false)
        .unwrap();
    c.update("down", "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))")
        .unwrap();
    let reason = |c: &Codebase| {
        stored_todo(c)
            .into_iter()
            .find(|(n, _)| n == "pinned")
            .map(|(_, r)| r)
    };
    let stale = reason(&c).expect("`pinned` is in todo");
    assert!(stale.starts_with("type.effect_mismatch: "), "{stale}");
    // Reaffirming re-checks `pinned`, which still names `unbox`: its reason says so.
    c.update("down", "(assume-total down)").unwrap();
    let fresh = reason(&c).expect("it still fails");
    assert!(fresh.starts_with("resolve.unknown_"), "{fresh}");
    assert!(fresh.contains("lib.mylib.unbox"), "{fresh}");
}

#[test]
fn a_removed_name_that_comes_back_changed_is_propagated() {
    // A different member of the same type: its users move to it and leave todo.
    let mut c = user();
    let boxed = c.view("boxed").unwrap().item.hash;
    c.upgrade("lib.mylib", &lib_without_unbox(), "t", false)
        .unwrap();
    let u = c
        .upgrade(
            "lib.mylib",
            &lib_with_unbox("(def unbox (fn (b) (match b ((MkBox n) (+ n 0)))))", "3"),
            "t",
            false,
        )
        .unwrap();
    assert!(u.todo.is_empty(), "{u:?}");
    let moved: Vec<&str> = u.moved.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(moved, ["boxed"]);
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    assert_ne!(c.view("boxed").unwrap().item.hash, boxed);
    // A different type: the removal reason gives way to the propagation's.
    let mut c = user();
    c.upgrade("lib.mylib", &lib_without_unbox(), "t", false)
        .unwrap();
    let u = c
        .upgrade(
            "lib.mylib",
            &lib_with_unbox("(def unbox (fn (b) (match b ((MkBox n) (< 0 n)))))", "3"),
            "t",
            false,
        )
        .unwrap();
    let todo: Vec<(&str, &str)> = u
        .todo
        .iter()
        .map(|t| (t.name.as_str(), t.reason.as_str()))
        .collect();
    assert_eq!(
        todo,
        [(
            "boxed",
            "lib.upgraded: its type would change with the new definitions"
        )]
    );
    let stored: Vec<(String, String)> = c
        .todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.name, t.reason))
        .collect();
    assert_eq!(
        stored,
        [(
            "boxed".to_string(),
            "lib.upgraded: its type would change with the new definitions".to_string()
        )]
    );
}

#[test]
fn a_failing_dry_run_returns_its_error_and_changes_nothing() {
    let mut c = user();
    let before = (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap());
    let mut bad = lib_v("(+ n n)", "", "2");
    bad.sources.retain(|s| s.name != "unbox");
    for dry_run in [true, false] {
        assert_eq!(
            code(c.upgrade("lib.mylib", &bad, "t", dry_run)),
            "lib.state_mismatch"
        );
        assert_eq!(
            (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap()),
            before
        );
    }
}

#[test]
fn re_tagging_the_same_state_records_the_new_version() {
    let mut c = user();
    let before = c.ls("").unwrap();
    let b = lib_v("(* 2 n)", "", "1.0.1");
    assert_eq!(
        c.upgrade("lib.mylib", &b, "elsewhere", true).unwrap(),
        Upgrade::default()
    );
    assert_eq!(c.libs().unwrap()[0].version, "1");
    assert_eq!(
        c.upgrade("lib.mylib", &b, "elsewhere", false).unwrap(),
        Upgrade::default()
    );
    let row = &c.libs().unwrap()[0];
    assert_eq!(
        (row.version.as_str(), row.source.as_str()),
        ("1.0.1", "elsewhere")
    );
    assert_eq!(c.ls("").unwrap(), before);
}

#[test]
fn an_upgrade_to_another_library_is_refused() {
    let mut c = user();
    let before = (c.libs().unwrap(), c.ls("").unwrap());
    let mut dev = cb();
    dev.define("(namespace mylib)\n(def twice (fn (n) (* 2 n)))")
        .unwrap();
    let other = dev.pack("mylib", Some("other"), Some("2")).unwrap();
    // Also when its state is the library's own (the no-op path).
    let mut renamed = lib_v("(* 2 n)", "", "1");
    renamed.manifest.name = "other".to_string();
    for b in [&other, &renamed] {
        for dry_run in [true, false] {
            let ds = c.upgrade("lib.mylib", b, "t", dry_run).unwrap_err();
            assert_eq!(ds[0].code, "lib.different_library", "{ds:?}");
            assert_eq!(
                ds[0].message,
                "the bundle is the library `other`, but `lib.mylib` holds `mylib`"
            );
            assert_eq!(
                ds[0].hint.as_deref(),
                Some(
                    "install it at another mount, or remove `lib.mylib` first and then install it"
                )
            );
            assert_eq!((c.libs().unwrap(), c.ls("").unwrap()), before);
        }
    }
}

#[test]
fn the_no_op_path_still_validates_the_bundle() {
    let mut c = user();
    let before = c.libs().unwrap();
    let mut bad_name = lib_v("(* 2 n)", "", "1");
    bad_name.manifest.name = "a.b".to_string();
    let mut bad_version = lib_v("(* 2 n)", "", "1");
    bad_version.manifest.version = "1\n2".to_string();
    // Same state and no nested mounts, but the manifest lists a dependency it doesn't bundle.
    let mut bad_deps = lib_v("(* 2 n)", "", "1");
    let other = b_at("0", "1");
    bad_deps.manifest.deps.push(alang_store::DepEntry {
        key: "b".to_string(),
        version: other.manifest.version.clone(),
        state: other.manifest.state,
    });
    for bad in [&bad_name, &bad_version, &bad_deps] {
        for dry_run in [true, false] {
            assert_eq!(
                code(c.upgrade("lib.mylib", bad, "t", dry_run)),
                "lib.bad_bundle"
            );
            assert_eq!(c.libs().unwrap(), before);
        }
    }
}

#[test]
fn only_code_naming_a_removed_name_is_flagged() {
    // lib.a and lib.c share b's groups; `mine` uses lib.c's copy of `inc`, the same member as
    // lib.a's. Upgrading lib.a to a b without `inc` must not flag it.
    let b1 = b_at("41", "1");
    let mut c = cb();
    c.install(&on_b("a", &b1), None, "t").unwrap();
    c.install(&on_b("c", &b1), None, "t").unwrap();
    c.define("(def mine (lib.c.lib.b.inc 1))\n(def theirs (lib.a.lib.b.inc 1))")
        .unwrap();
    let mut devb = cb();
    devb.define("(namespace b)\n(def base 41)").unwrap();
    let b2 = devb.pack("b", None, Some("2")).unwrap();
    let mut d = cb();
    d.install(&b2, Some("a.lib.b"), "t").unwrap();
    d.define("(namespace a)\n(def top (+ lib.b.base 1))")
        .unwrap();
    let a2 = d.pack("a", None, Some("2")).unwrap();
    let u = c.upgrade("lib.a", &a2, "t", false).unwrap();
    assert!(
        u.removed.iter().any(|(_, n)| n == "lib.a.lib.b.inc"),
        "{u:?}"
    );
    let todo: Vec<(&str, &str)> = u
        .todo
        .iter()
        .map(|t| (t.name.as_str(), t.reason.as_str()))
        .collect();
    assert_eq!(
        todo,
        [(
            "theirs",
            "lib.removed: term `lib.a.lib.b.inc` was removed from `lib.a`"
        )]
    );
}

#[test]
fn users_of_a_removed_data_type_and_its_constructors_are_flagged() {
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    c.define("(def mk (lib.mylib.MkBox 1))\n(def is-box (fn (b) (match b ((MkBox _) true))))")
        .unwrap();
    let mut dev = cb();
    dev.define("(namespace mylib)\n(def twice (fn (n) (* 2 n)))")
        .unwrap();
    let u = c
        .upgrade(
            "lib.mylib",
            &dev.pack("mylib", None, Some("2")).unwrap(),
            "t",
            false,
        )
        .unwrap();
    let mut todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    todo.sort_unstable();
    assert_eq!(todo, ["is-box", "mk"]);
    assert!(
        u.todo.iter().all(|t| t.reason.starts_with("lib.removed: ")),
        "{u:?}"
    );
    // A constructor's user names the data type it belongs to.
    let mk = u.todo.iter().find(|t| t.name == "mk").unwrap();
    assert_eq!(
        mk.reason,
        "lib.removed: data `lib.mylib.Box` was removed from `lib.mylib`"
    );
}

#[test]
fn a_removal_reason_names_the_kind() {
    let mut c = user();
    let r = c.remove_lib("lib.mylib", true).unwrap();
    let t = r.todo.iter().find(|t| t.name == "quad").unwrap();
    assert_eq!(
        t.reason,
        "lib.removed: term `lib.mylib.twice` was removed from `lib.mylib`"
    );
}

#[test]
fn removing_a_used_library_needs_force() {
    let mut c = user();
    let ds = c.remove_lib("lib.mylib", false).unwrap_err();
    assert_eq!(ds[0].code, "lib.in_use");
    assert!(ds[0].message.contains("`quad`"), "{}", ds[0].message);
    let r = c.remove_lib("lib.mylib", true).unwrap();
    assert!(r.names > 0);
    assert!(
        r.todo
            .iter()
            .any(|t| t.name == "boxed" && t.reason.starts_with("lib.removed: "))
    );
    assert!(c.libs().unwrap().is_empty());
    assert!(c.ls("lib.").unwrap().is_empty());
    // An unused one goes quietly.
    let mut c = installed(&lib_v("(* 2 n)", "", "1"), None);
    assert!(c.remove_lib("lib.mylib", false).unwrap().todo.is_empty());
    assert_eq!(code(c.remove_lib("lib.mylib", false)), "lib.not_found");
}

#[test]
fn a_shared_member_used_through_another_mount_is_not_in_use() {
    let b1 = b_at("41", "1");
    let mut c = cb();
    c.install(&on_b("a", &b1), None, "t").unwrap();
    c.install(&on_b("c", &b1), None, "t").unwrap();
    c.define("(def mine (lib.c.lib.b.inc 1))").unwrap();
    let r = c.remove_lib("lib.a", false).unwrap();
    assert!(r.todo.is_empty(), "{r:?}");
    assert_eq!(
        c.libs()
            .unwrap()
            .iter()
            .filter(|l| l.mount.starts_with("lib.a"))
            .count(),
        0
    );
    assert!(c.view("lib.c.lib.b.inc").is_ok());
}

#[test]
fn only_a_top_level_mount_can_be_removed() {
    let mut c = cb();
    c.install(&on_b("a", &b_at("41", "1")), None, "t").unwrap();
    assert_eq!(code(c.remove_lib("lib.a.lib.b", true)), "lib.read_only");
    assert_eq!(code(c.remove_lib("lib.nope", true)), "lib.not_found");
}

#[test]
fn a_failed_removal_changes_nothing() {
    let mut c = user();
    let before = (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap());
    assert!(c.remove_lib("lib.mylib", false).is_err());
    assert_eq!(
        (c.ls("").unwrap(), c.libs().unwrap(), c.todo().unwrap()),
        before
    );
}

#[test]
fn a_forced_removal_leaves_the_old_members_loadable() {
    let mut c = user();
    let old = c.view("quad").unwrap().item.hash;
    c.remove_lib("lib.mylib", true).unwrap();
    assert!(c.term_group(&old).is_ok());
}

/// A user `geo.area` (with a spec) and `geo.internal.h`, plus the installed library `a`: its
/// `top` (with a spec), `internal.h` and its own dependency `b`.
fn listing_fixture() -> Codebase {
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    let mut a = cb();
    a.install(
        &dev.pack("b", None, Some("1")).unwrap(),
        Some("a.lib.b"),
        "t",
    )
    .unwrap();
    a.define("(namespace a)\n(def top lib.b.base)").unwrap();
    a.define("(namespace a)\n(spec top : Int (prop pos (fn (x) (eq x x))))")
        .unwrap();
    a.define("(namespace a.internal)\n(def h 1)").unwrap();
    let mut c = installed(&a.pack("a", None, Some("1")).unwrap(), None);
    c.define("(namespace geo)\n(def area 1)").unwrap();
    c.define("(namespace geo)\n(spec area : Int (prop pos (fn (x) (eq x x))))")
        .unwrap();
    c.define("(namespace geo.internal)\n(def h 2)").unwrap();
    c
}

fn terms(c: &Codebase, l: &Listing) -> Vec<String> {
    c.list(l)
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Term)
        .map(|i| i.name)
        .collect()
}

fn lst(prefix: &str, ns: Option<&str>, libs: bool) -> Listing {
    Listing {
        prefix: prefix.into(),
        namespace: ns.map(Into::into),
        include_libs: libs,
        internal: false,
    }
}

#[test]
fn listings_hide_libraries_and_internal_names_by_default() {
    let c = listing_fixture();
    assert_eq!(terms(&c, &Listing::default()), ["geo.area"]);
    assert_eq!(terms(&c, &lst("", None, true)), ["geo.area", "lib.a.top"]);
    assert_eq!(
        terms(&c, &lst("", Some("lib.a"), false)),
        ["lib.a.internal.h", "lib.a.top"]
    );
    assert_eq!(
        terms(&c, &lst("", Some("lib.a.lib.b"), false)),
        ["lib.a.lib.b.base"]
    );
    assert_eq!(
        terms(&c, &lst("", Some("geo"), false)),
        ["geo.area", "geo.internal.h"]
    );
    // internal names are judged from the given namespace
    assert_eq!(
        terms(&c, &lst("", Some("geo.internal"), false)),
        ["geo.internal.h"]
    );
    assert_eq!(
        terms(&c, &lst("", Some("other"), false)),
        Vec::<String>::new()
    );
}

#[test]
fn a_prefix_combines_with_the_defaults() {
    let c = listing_fixture();
    assert_eq!(terms(&c, &lst("geo", None, false)), ["geo.area"]);
    assert_eq!(terms(&c, &lst("lib.a", None, false)), Vec::<String>::new());
    assert_eq!(terms(&c, &lst("lib.a", None, true)), ["lib.a.top"]);
    assert_eq!(
        terms(&c, &lst("lib.a.lib", None, true)),
        Vec::<String>::new()
    );
    assert_eq!(
        terms(&c, &lst("lib.a.i", Some("lib.a"), false)),
        ["lib.a.internal.h"]
    );
}

#[test]
fn spec_rows_are_judged_by_their_target() {
    let c = listing_fixture();
    let specs = |l: &Listing| -> Vec<String> {
        c.list(l)
            .unwrap()
            .into_iter()
            .filter(|i| i.kind == Kind::Spec)
            .map(|i| i.name)
            .collect()
    };
    let user = specs(&Listing::default());
    assert_eq!(user.len(), 1, "{user:?}");
    assert!(user[0].starts_with("geo.area"));
    let all = specs(&lst("", None, true));
    assert_eq!(all.len(), 2, "{all:?}");
    assert!(all.iter().any(|n| n.starts_with("lib.a.top")));
    assert_eq!(specs(&lst("", Some("lib.a"), false)).len(), 1);
}

#[test]
fn find_in_applies_the_same_filters() {
    let c = listing_fixture();
    let names = |pat: &str, l: &Listing| -> Vec<String> {
        c.find_in(pat, l)
            .unwrap()
            .0
            .into_iter()
            .map(|i| i.name)
            .collect()
    };
    assert_eq!(
        names("Int", &lst("", None, true)),
        ["geo.area", "lib.a.top"]
    );
    assert_eq!(names("Int", &Listing::default()), ["geo.area"]);
    assert_eq!(
        names("Int", &lst("", Some("geo"), false)),
        ["geo.area", "geo.internal.h"]
    );
    assert_eq!(
        names("Int", &lst("", Some("lib.a.lib.b"), false)),
        ["lib.a.lib.b.base"]
    );
}

#[test]
fn a_trusted_install_records_the_state_its_contents_hash_to() {
    // As `alang migrate` sees a bundle packed under the old hashing: every state is wrong.
    let mut b = a_on_b();
    let wrong = Hash::from_hex(&"ab".repeat(32)).unwrap();
    b.manifest.state = wrong;
    b.manifest.deps[0].state = wrong;
    b.deps[0].1.manifest.state = wrong;
    assert_eq!(code(cb().install(&b, None, "t")), "lib.state_mismatch");
    let mut c = cb();
    let rows = c.install_trusted(&b, None, "builtin").unwrap();
    assert_eq!(rows.len(), 2);
    for l in c.libs().unwrap() {
        assert_eq!(l.state, c.state_hash(&l.mount).unwrap(), "{}", l.mount);
        assert_eq!(l.source, "builtin");
    }
    assert!(c.view("lib.a.top").is_ok());
    // A bundle whose shape is wrong is still refused.
    let mut bad = b.clone();
    bad.deps.clear();
    assert_eq!(
        code(cb().install_trusted(&bad, None, "t")),
        "lib.bad_bundle"
    );
}

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))";
const RUN: &str = "(def run (fn (s) (handle (lib.st.incr) (get (k) (k s)) (put (v k) (k unit)))))";

fn st_lib(effect: &str, version: &str) -> Bundle {
    let mut dev = cb();
    dev.define(&format!(
        "(namespace st)\n{effect}\n(def incr (fn () (put (+ (get) 1))))"
    ))
    .unwrap();
    dev.pack("st", None, Some(version)).unwrap()
}

#[test]
fn a_library_effect_installs_under_the_mount_and_is_handled_by_its_users() {
    let mut dev = cb();
    dev.define(&format!("(namespace st)\n{STATE}")).unwrap();
    let b = st_lib(STATE, "1");
    assert!(
        b.sources
            .iter()
            .any(|s| s.kind == Kind::Effect && s.name == "State")
    );
    let mut c = installed(&b, None);
    assert_eq!(
        dev.view("st.State").unwrap().item.hash,
        c.view("lib.st.State").unwrap().item.hash
    );
    assert_eq!(c.view("lib.st.State").unwrap().item.kind, Kind::Effect);
    c.define(RUN).unwrap();
    c.define("(def run2 (fn (s) (handle (lib.st.get) (lib.st.get (k) (k s)) (lib.st.put (v k) (k unit)))))")
        .unwrap();
    // The state hash covers the effect: changing it changes the state.
    let other = st_lib(
        "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))",
        "2",
    );
    assert_ne!(other.manifest.state, b.manifest.state);
}

#[test]
fn upgrading_a_library_whose_effect_gained_an_operation_sends_handlers_to_todo() {
    let mut c = installed(&st_lib(STATE, "1"), None);
    c.define(RUN).unwrap();
    let v2 = st_lib(
        "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))",
        "2",
    );
    let u = c.upgrade("lib.st", &v2, "test", false).unwrap();
    let t = u
        .todo
        .iter()
        .find(|t| t.name == "run")
        .expect("run goes to todo");
    assert!(
        t.reason.contains("type.handler_ops") && t.reason.contains("reset"),
        "{}",
        t.reason
    );
}

#[test]
fn a_library_with_twin_effects_and_a_user_of_both_installs() {
    let mut dev = cb();
    dev.define("(namespace m.a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    dev.define("(namespace m.b)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    dev.define("(namespace m)\n(def f (fn () (handle (a.ask) (b.ask (k) (k 1)))))")
        .unwrap();
    let b = dev.pack("m", None, Some("1")).unwrap();
    let c = installed(&b, None);
    assert_eq!(
        c.view("lib.m.a.Ask").unwrap().item.hash,
        c.view("lib.m.b.Ask").unwrap().item.hash
    );
    assert_eq!(
        dev.view("m.f").unwrap().item.hash,
        c.view("lib.m.f").unwrap().item.hash
    );
}

#[test]
fn a_library_whose_effect_reaches_its_data_installs_at_two_mounts() {
    let mut dev = cb();
    dev.define(
        "(namespace m)\n(data T (MkT Int))\n(effect E (e : (-> T)))\n(def g (fn () (MkT 1)))",
    )
    .unwrap();
    let b = dev.pack("m", None, Some("1")).unwrap();
    let mut c = installed(&b, None);
    c.install(&b, Some("vendor.m2"), "test").unwrap();
    assert_eq!(
        c.view("lib.m.g").unwrap().item.hash,
        c.view("vendor.m2.g").unwrap().item.hash
    );
}

#[test]
fn the_state_hash_covers_effects_nothing_uses_and_their_names() {
    let state = |src: &str| {
        let mut c = cb();
        c.define(&format!("(namespace m)\n(def one 1)\n{src}"))
            .unwrap();
        c.pack("m", None, Some("1")).unwrap().manifest.state
    };
    let base = state("");
    let with = state("(effect Ask (ask : (-> Int)))");
    let renamed = state("(effect Tell (ask : (-> Int)))");
    let op_renamed = state("(effect Ask (tell : (-> Int)))");
    assert_ne!(base, with);
    assert_ne!(with, renamed);
    assert_ne!(with, op_renamed);
}

#[test]
fn an_upgrade_that_removes_a_used_effect_sends_its_users_to_todo() {
    let mut c = installed(&st_lib(STATE, "1"), None);
    c.define(RUN).unwrap();
    c.define("(def peek (fn () (lib.st.get)))").unwrap();
    let mut dev = cb();
    dev.define("(namespace st)\n(def incr (fn () 1))").unwrap();
    let v2 = dev.pack("st", None, Some("2")).unwrap();
    let u = c.upgrade("lib.st", &v2, "test", false).unwrap();
    assert!(
        u.removed
            .contains(&(Kind::Effect, "lib.st.State".to_string())),
        "{:?}",
        u.removed
    );
    for n in ["run", "peek"] {
        let t = u
            .todo
            .iter()
            .find(|t| t.name == n)
            .unwrap_or_else(|| panic!("{n}: {:?}", u.todo));
        assert!(t.reason.starts_with("lib.removed: "), "{n}: {}", t.reason);
    }
}
