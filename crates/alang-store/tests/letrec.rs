//! `letrec` in the store: define, `view`, export and import, and hash stability (LR1).

use alang_store::*;

const SRC: &str = "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
                   (od : (-> Int Bool) (fn (k) (if (eq k 0) false (ev (- k 1)))))) \
                   (ev n))))";

/// `SRC` with the members renamed by hand: `ev` to `even`, `od` to `odd`.
const RENAMED: &str = "(def ev? (fn (n) (letrec ((even (fn (k) (if (eq k 0) true (odd (- k 1))))) \
                       (odd : (-> Int Bool) (fn (k) (if (eq k 0) false (even (- k 1)))))) \
                       (even n))))";

fn defined(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
    c
}

/// Imports `sources` into a fresh image, as `alang import` does.
fn imported(sources: &[Source]) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.import_batches(
        &sources
            .iter()
            .map(|s| s.source.as_str())
            .collect::<Vec<_>>(),
    )
    .unwrap_or_else(|ds| panic!("{sources:#?}: {ds:#?}"));
    c
}

#[test]
fn a_letrec_is_defined_viewed_and_hashed_stably() {
    let a = defined(SRC);
    let v = a.view("ev?").unwrap();
    assert!(v.source.contains("(letrec ((ev (fn (k)"), "{}", v.source);
    assert!(
        v.source.contains("(od : (-> Int Bool) (fn (k)"),
        "{}",
        v.source
    );
    // `k` counts down an Int, which is not structural: the group adds `div` to its caller.
    assert_eq!(v.item.type_text, "(-> Int (! [div] Bool))");
    // The same source defines the same hash in a fresh image.
    let b = defined(SRC);
    assert_eq!(b.view("ev?").unwrap().item.hash, v.item.hash);
    // The viewed source defines the same hash again.
    let c = defined(&v.source);
    assert_eq!(c.view("ev?").unwrap().item.hash, v.item.hash);
    // Renaming the members changes nothing hashed (members are de Bruijn binders).
    let d = defined(RENAMED);
    let renamed = d.view("ev?").unwrap();
    assert_eq!(renamed.item.hash, v.item.hash);
    // The names are kept in the stored source: `view` prints them as written.
    assert!(
        renamed.source.contains("(letrec ((even (fn (k)"),
        "{}",
        renamed.source
    );
}

#[test]
fn the_called_member_and_a_narrowing_annotation_change_the_hash() {
    let h = defined(SRC).view("ev?").unwrap().item.hash;
    // The body calls the other member.
    let other = SRC.replace("(ev n))))", "(od n))))");
    assert_ne!(defined(&other).view("ev?").unwrap().item.hash, h);
    // Each member's type is hashed. An annotation that states the inferred type adds nothing,
    let bare = SRC.replace("(od : (-> Int Bool) (fn", "(od (fn");
    assert_eq!(defined(&bare).view("ev?").unwrap().item.hash, h);
    // but one that narrows a member's type changes the hash.
    let poly = "(def f (fn (n) (letrec ((id (fn (x) x))) (id n))))";
    let narrow = "(def f (fn (n) (letrec ((id : (-> Int Int) (fn (x) x))) (id n))))";
    assert_ne!(
        defined(poly).view("f").unwrap().item.hash,
        defined(narrow).view("f").unwrap().item.hash
    );
}

#[test]
fn export_and_import_round_trip_a_letrec() {
    let a = defined(SRC);
    let v = a.view("ev?").unwrap();
    // `sources` is what `alang export` writes, one file per name; it refuses a source that
    // would not read back as its stored form (`export.unprintable`).
    let srcs = a.sources().unwrap();
    let s = srcs.iter().find(|s| s.name == "ev?").unwrap();
    assert_eq!(s.kind, Kind::Term);
    assert_eq!(s.source, v.source);
    let b = imported(&srcs);
    let w = b.view("ev?").unwrap();
    assert_eq!(w.item.hash, v.item.hash);
    assert_eq!(w.item.type_text, v.item.type_text);
    // Exporting the imported image gives the same text.
    assert_eq!(b.sources().unwrap(), srcs);
}

/// Members that shadow a global, and a global reached by its full name past a member that
/// shadows its short name, print back as they resolved.
#[test]
fn a_member_shadowing_a_global_views_and_exports_as_it_resolved() {
    let src = "(namespace geo)\n\
               (def od (fn (k) (eq k 1)))\n\
               (def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
               (od (fn (k) (if (eq k 0) (geo.od k) (ev (- k 1)))))) (ev n))))";
    let a = defined(src);
    let v = a.view("geo.ev?").unwrap();
    assert!(v.source.starts_with("(namespace geo)\n"), "{}", v.source);
    // The member `od` is printed as a local, and the global past it keeps its full name.
    assert!(
        v.source
            .contains("(od (fn (k) (if (eq k 0) (geo.od k) (ev (- k 1)))))"),
        "{}",
        v.source
    );
    assert!(
        v.source.contains("(if (eq k 0) true (od (- k 1)))"),
        "{}",
        v.source
    );
    // It refers to the global `geo.od`: changing that changes `geo.ev?`.
    let other = defined(&src.replace("(eq k 1)))", "(eq k 2)))"));
    assert_ne!(other.view("geo.ev?").unwrap().item.hash, v.item.hash);
    let srcs = a.sources().unwrap();
    let b = imported(&srcs);
    assert_eq!(b.view("geo.ev?").unwrap().item.hash, v.item.hash);
    assert_eq!(
        b.view("geo.od").unwrap().item.hash,
        a.view("geo.od").unwrap().item.hash
    );
    assert_eq!(b.sources().unwrap(), srcs);
}

/// A member name may not be dotted, as for `let`: it could not print as a local.
#[test]
fn a_dotted_member_name_is_refused() {
    for src in [
        "(def a (fn (n) (letrec ((geo.step (fn (k) (geo.step k)))) (geo.step n))))",
        "(namespace geo)\n(def step (fn (k) k))\n\
         (def c (fn (n) (letrec ((geo.step (fn (k) (step k)))) (geo.step n))))",
    ] {
        let ds = Codebase::open_in_memory().unwrap().define(src).unwrap_err();
        assert_eq!(ds[0].code, "resolve.bad_segment", "{src}: {ds:#?}");
    }
}

/// A local group reached through an `(assume-total …)`ed callee keeps its `div` on the
/// definition that owns it: the claim covers the callee, not the group (LR1 §2).
#[test]
fn an_assumed_total_callee_does_not_hide_a_local_groups_div() {
    let mut c = defined(
        "(def h : (forall (e) (-> (-> Int (! [div | e] Int)) Int (! [div | e] Int))) \
         (fn (f k) (f k)))",
    );
    c.define("(assume-total h)").unwrap();
    c.define("(def loops (fn (k) (letrec ((go (fn (x) (+ 1 (go x))))) (h (fn (y) (go y)) k))))")
        .unwrap();
    assert_eq!(
        c.view("loops").unwrap().item.type_text,
        "(-> Int (! [div] Int))"
    );
}
