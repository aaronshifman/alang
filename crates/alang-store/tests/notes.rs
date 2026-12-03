#![allow(clippy::result_large_err)]

use alang_store::*;

fn cb() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

fn code<T: std::fmt::Debug>(r: Result<T, alang_syntax::Diagnostic>) -> String {
    r.unwrap_err().code
}

#[test]
fn notes_are_added_listed_edited_and_deleted() {
    let mut c = cb();
    c.define("(data (Box a) (MkBox a))\n(def f 1)").unwrap();
    assert!(c.notes("f").unwrap().is_empty());
    assert_eq!(c.note_add("f", "first\n\n").unwrap(), 1);
    assert_eq!(c.note_add("f", "second\nline").unwrap(), 2);
    assert_eq!(
        c.note_add("Box", "a type note").unwrap(),
        1,
        "ids are per name"
    );
    let ns = c.notes("f").unwrap();
    let got: Vec<(u32, &str, bool)> = ns
        .iter()
        .map(|n| (n.id, n.text.as_str(), n.stale))
        .collect();
    assert_eq!(got, vec![(1, "first", false), (2, "second\nline", false)]);
    assert_eq!(ns[0].at.hash, c.view("f").unwrap().item.hash);
    assert!(
        ns[0].created.ends_with('Z') && ns[0].created.len() == 20,
        "{}",
        ns[0].created
    );
    c.note_edit("f", 1, "first, edited").unwrap();
    assert_eq!(c.notes("f").unwrap()[0].text, "first, edited");
    assert_eq!(
        c.notes("f").unwrap()[0].created,
        ns[0].created,
        "edit keeps the date"
    );
    c.note_delete("f", 2).unwrap();
    assert_eq!(c.notes("f").unwrap().len(), 1);
    assert_eq!(c.notes("Box").unwrap()[0].text, "a type note");
}

#[test]
fn ids_are_never_reused() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.note_add("f", "a").unwrap();
    c.note_add("f", "b").unwrap();
    c.note_delete("f", 2).unwrap();
    assert_eq!(c.note_add("f", "c").unwrap(), 3);
}

#[test]
fn bad_note_calls_are_rejected() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    assert_eq!(code(c.note_add("nope", "x")), "store.not_found");
    assert_eq!(code(c.notes("nope")), "store.not_found");
    assert_eq!(code(c.note_add("f", "  \n\t")), "notes.empty");
    assert_eq!(
        code(c.note_add("f", &"x".repeat(MAX_NOTE + 1))),
        "notes.too_large"
    );
    c.note_add("f", &"x".repeat(MAX_NOTE)).unwrap();
    assert_eq!(code(c.note_edit("f", 9, "x")), "notes.unknown_id");
    assert_eq!(code(c.note_delete("f", 9)), "notes.unknown_id");
    assert_eq!(code(c.note_edit("f", 1, "")), "notes.empty");
    assert_eq!(code(c.note_add("nope", "")), "store.not_found");
    assert_eq!(code(c.note_edit("nope", 1, "")), "store.not_found");
    assert_eq!(code(c.note_delete("nope", 1)), "store.not_found");
}

#[test]
fn update_makes_notes_stale_and_edit_refreshes_them() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.note_add("f", "returns one").unwrap();
    c.update("f", "(def f 2)").unwrap();
    assert!(c.notes("f").unwrap()[0].stale);
    c.note_add("f", "new note").unwrap();
    let ns = c.notes("f").unwrap();
    assert_eq!((ns[0].stale, ns[1].stale), (true, false));
    c.note_edit("f", 1, "returns two").unwrap();
    assert!(!c.notes("f").unwrap()[0].stale);
}

#[test]
fn aliases_have_separate_notes() {
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    c.define("(def g 1)").unwrap();
    c.note_add("f", "on f").unwrap();
    assert!(c.notes("g").unwrap().is_empty());
}

#[test]
fn rename_moves_notes_and_their_ids() {
    let mut c = cb();
    c.define("(data (Box a) (MkBox a))\n(def f 1)").unwrap();
    c.note_add("f", "a").unwrap();
    c.note_add("f", "b").unwrap();
    c.note_delete("f", 2).unwrap();
    c.note_add("Box", "boxed").unwrap();
    c.rename(Kind::Term, "f", "g").unwrap();
    c.rename(Kind::Data, "Box", "Crate").unwrap();
    let ns = c.notes("g").unwrap();
    assert_eq!(
        (ns.len(), ns[0].text.as_str(), ns[0].stale),
        (1, "a", false)
    );
    assert_eq!(
        c.note_add("g", "c").unwrap(),
        3,
        "the id sequence moved too"
    );
    assert_eq!(c.notes("Crate").unwrap()[0].text, "boxed");
    // The old name is free and starts with no notes.
    c.define("(def f 5)").unwrap();
    assert!(c.notes("f").unwrap().is_empty());
    assert_eq!(c.note_add("f", "fresh").unwrap(), 1);
}

#[test]
fn view_and_ls_show_only_a_summary() {
    let mut c = cb();
    c.define("(def f 1)\n(def g 2)").unwrap();
    assert_eq!(c.view("f").unwrap().notes, None);
    c.note_add("f", "héllo").unwrap();
    c.note_add("f", "abc").unwrap();
    let v = c.view("f").unwrap();
    let s = v.notes.unwrap();
    assert_eq!((s.count, s.stale, s.chars), (2, 0, 8));
    assert_eq!(s.marker(), "; notes: 2, 8 chars");
    assert!(!v.source.contains("héllo"), "the text stays hidden");
    c.update("f", "(def f 3)").unwrap();
    let s = c.view("f").unwrap().notes.unwrap();
    assert_eq!(s.marker(), "; notes: 2 (2 stale), 8 chars");
    let counts: Vec<(String, u32)> = c
        .ls("")
        .unwrap()
        .into_iter()
        .map(|i| (i.name, i.notes))
        .collect();
    assert_eq!(counts, vec![("f".to_string(), 2), ("g".to_string(), 0)]);
    // An old member viewed by hash has no current name, so no notes.
    let old = c.history("f").unwrap()[0].new.unwrap();
    assert_eq!(c.view(&old.hash.to_string()).unwrap().notes, None);
}

#[test]
fn find_notes_matches_text_and_returns_ids() {
    let mut c = cb();
    c.define(
        "(data (Box a) (MkBox a))\n(def mul (fn (x y) (* x y)))\n(def add (fn (x y) (+ x y)))",
    )
    .unwrap();
    c.note_add("mul", "wraps on overflow").unwrap();
    c.note_add("mul", "commutative").unwrap();
    c.note_add("mul", "Overflow is silent").unwrap();
    c.note_add("Box", "no overflow here").unwrap();
    c.note_add("add", "commutative").unwrap();
    let found: Vec<(String, Vec<u32>)> = c
        .find_notes("overflow")
        .unwrap()
        .into_iter()
        .map(|i| (i.name, i.matched_notes))
        .collect();
    assert_eq!(
        found,
        vec![("Box".to_string(), vec![1]), ("mul".to_string(), vec![1])],
        "case-sensitive, sorted by name"
    );
    let items = c.find_notes("commutative").unwrap();
    assert_eq!(items[1].type_text, "(-> Int Int Int)");
    assert_eq!(items[1].notes, 3);
    assert!(c.find_notes("absent").unwrap().is_empty());
    assert_eq!(c.find_notes("").unwrap_err().code, "notes.empty");
    // A plain type search never reports matched notes.
    assert!(
        c.find("(-> Int Int Int)")
            .unwrap()
            .iter()
            .all(|i| i.matched_notes.is_empty())
    );
}

#[test]
fn all_notes_and_restore_round_trip() {
    let mut c = cb();
    c.define("(data (Box a) (MkBox a))\n(def f 1)\n(def g 2)")
        .unwrap();
    c.note_add("f", "one").unwrap();
    c.note_add("f", "two").unwrap();
    c.note_delete("f", 1).unwrap();
    c.note_add("Box", "boxed").unwrap();
    c.update("f", "(def f 9)").unwrap();
    let all = c.all_notes().unwrap();
    let keys: Vec<(Kind, &str)> = all.iter().map(|s| (s.kind, s.name.as_str())).collect();
    assert_eq!(
        keys,
        vec![(Kind::Data, "Box"), (Kind::Term, "f")],
        "same order as sources()"
    );

    let mut d = cb();
    d.define("(data (Box a) (MkBox a))\n(def f 9)\n(def g 2)")
        .unwrap();
    for set in &all {
        d.restore_notes(set).unwrap();
    }
    assert_eq!(
        d.notes("f").unwrap(),
        c.notes("f").unwrap(),
        "ids, dates, stamps and staleness"
    );
    assert!(d.notes("f").unwrap()[0].stale);
    assert_eq!(
        d.note_add("f", "three").unwrap(),
        3,
        "next id follows the highest restored"
    );
    // Restoring onto a name that is not bound is refused.
    let orphan = NoteSet {
        kind: Kind::Term,
        name: "nope".into(),
        notes: all[1].notes.clone(),
    };
    assert_eq!(
        d.restore_notes(&orphan).unwrap_err().code,
        "store.not_found"
    );
}

#[test]
fn restore_notes_rolls_back_on_a_bad_note() {
    let mut src = cb();
    src.define("(def f 1)").unwrap();
    src.note_add("f", "keep").unwrap();
    let good = src.notes("f").unwrap().remove(0);
    let mut c = cb();
    c.define("(def f 1)").unwrap();
    let set = NoteSet {
        kind: Kind::Term,
        name: "f".into(),
        notes: vec![
            good.clone(),
            Note {
                id: 2,
                text: String::new(),
                ..good
            },
        ],
    };
    assert_eq!(c.restore_notes(&set).unwrap_err().code, "notes.empty");
    assert!(c.notes("f").unwrap().is_empty());
    assert_eq!(
        c.note_add("f", "x").unwrap(),
        1,
        "the id sequence is untouched"
    );
}

#[test]
fn repoint_note_marks_one_note_fresh_and_keeps_its_text() {
    let mut c = cb();
    c.define("(def f (fn (x) x))").unwrap();
    let a = c.note_add("f", "one").unwrap();
    let b = c.note_add("f", "two").unwrap();
    c.update("f", "(def f (fn (x) (+ x 1)))").unwrap();
    assert!(c.notes("f").unwrap().iter().all(|n| n.stale));
    let before = c.notes("f").unwrap();
    c.repoint_note(Kind::Term, "f", a).unwrap();
    let after = c.notes("f").unwrap();
    assert!(!after[0].stale && after[1].stale);
    assert_eq!(
        (&after[0].text, &after[0].created, after[1].at),
        (&before[0].text, &before[0].created, before[1].at)
    );
    assert_eq!(
        code(c.repoint_note(Kind::Term, "f", b + 1)),
        "notes.unknown_id"
    );
    assert_eq!(code(c.repoint_note(Kind::Term, "g", a)), "store.not_found");
}

#[test]
fn notes_named_resolves_a_unique_short_name() {
    let mut c = cb();
    c.define("(namespace geo)\n(def area (fn (n) (* n n)))\n(def tall 1)")
        .unwrap();
    c.define("(namespace geo.internal)\n(def h 2)").unwrap();
    c.note_add("geo.area", "squares").unwrap();
    let (name, ns) = c.notes_named("area").unwrap();
    assert_eq!(name, "geo.area");
    assert_eq!(ns.len(), 1);
    assert_eq!(ns[0].text, "squares");
    let (name, ns) = c.notes_named("geo.area").unwrap();
    assert_eq!((name.as_str(), ns.len()), ("geo.area", 1), "the exact name");
    assert_eq!(c.notes_named("internal.h").unwrap().0, "geo.internal.h");
    assert_eq!(
        c.notes("area").unwrap().len(),
        1,
        "notes resolves the same way"
    );
    let d = c.notes_named("nothing").unwrap_err();
    assert_eq!(d.code, "store.not_found");
    let d = c.notes_named("arae").unwrap_err();
    assert_eq!(d.code, "store.not_found");
    assert!(d.hint.is_some(), "the not-found hint is kept: {d:?}");
    let d = c.notes_named("ar").unwrap_err();
    assert_eq!(d.code, "store.not_found", "a suffix match is per segment");
}

#[test]
fn an_exact_name_wins_over_a_suffix_match() {
    let mut c = cb();
    c.define("(def area 1)").unwrap();
    c.define("(namespace geo)\n(def area 2)").unwrap();
    c.note_add("geo.area", "the namespaced one").unwrap();
    let (name, ns) = c.notes_named("area").unwrap();
    assert_eq!(name, "area");
    assert!(ns.is_empty());
}

#[test]
fn several_suffix_matches_are_ambiguous() {
    let mut c = cb();
    c.define("(namespace geo)\n(def area 1)").unwrap();
    c.define("(namespace shop)\n(def area 2)").unwrap();
    let d = c.notes_named("area").unwrap_err();
    assert_eq!(d.code, "store.ambiguous");
    assert!(
        d.message.contains("`geo.area`") && d.message.contains("`shop.area`"),
        "{}",
        d.message
    );
    assert_eq!(d.hint.as_deref(), Some("pass the full name"));
    assert_eq!(code(c.notes("area")), "store.ambiguous");
}

#[test]
fn a_spec_or_law_name_still_takes_no_notes() {
    let mut c = cb();
    c.define(
        "(namespace geo)\n(def area (fn (n) (* n n)))\n(law sq (fn (n) (eq (area n) (* n n))))",
    )
    .unwrap();
    assert_eq!(code(c.notes_named("geo.sq")), "notes.unsupported");
    assert_eq!(
        code(c.notes_named("sq")),
        "notes.unsupported",
        "a law's short name"
    );
}

#[test]
fn a_short_spec_name_takes_no_notes() {
    let mut c = cb();
    c.define(
        "(namespace geo)\n(spec area : (-> Int Int) (prop p (fn (n) (>= (area n) 0))))\n\
         (def area (fn (n) (* n n)))",
    )
    .unwrap();
    assert_eq!(code(c.notes_named("geo.area/p")), "notes.unsupported");
    assert_eq!(code(c.notes_named("area/p")), "notes.unsupported");
}

#[test]
fn a_law_does_not_make_a_definition_ambiguous() {
    let mut c = cb();
    c.define("(namespace y)\n(def sq (fn (n) (* n n)))")
        .unwrap();
    c.define("(namespace x)\n(law sq (fn (n) (eq (y.sq n) (* n n))))")
        .unwrap();
    assert_eq!(c.notes_named("sq").unwrap().0, "y.sq");
}

#[test]
fn library_names_count_as_suffix_matches() {
    let mut l = cb();
    l.define("(namespace mylib)\n(def unbox 1)\n(def twice 2)")
        .unwrap();
    l.note_add("mylib.twice", "doubles").unwrap();
    let b = l.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut c = cb();
    c.install(&b, None, "test").unwrap();
    let (name, ns) = c.notes_named("twice").unwrap();
    assert_eq!(name, "lib.mylib.twice");
    assert_eq!(ns[0].text, "doubles");
    assert_eq!(c.notes_named("mylib.twice").unwrap().0, "lib.mylib.twice");
    c.define("(namespace shop)\n(def unbox 3)").unwrap();
    let d = c.notes_named("unbox").unwrap_err();
    assert_eq!(d.code, "store.ambiguous", "a user name and a library name");
    assert!(
        d.message.contains("`lib.mylib.unbox`") && d.message.contains("`shop.unbox`"),
        "{}",
        d.message
    );
}

#[test]
fn dependency_mounts_are_not_suffix_matches() {
    let mut dev = cb();
    dev.define("(namespace b)\n(def base 41)").unwrap();
    dev.note_add("b.base", "the base").unwrap();
    let bb = dev.pack("b", None, Some("1")).unwrap();
    let mut a = cb();
    a.install(&bb, Some("a.lib.b"), "t").unwrap();
    a.define("(namespace a)\n(def top (+ 1 lib.b.base))")
        .unwrap();
    let ab = a.pack("a", None, Some("1")).unwrap();
    let mut c = cb();
    c.install(&ab, None, "t").unwrap();
    // Only the nested copy: hidden from short names, reachable by its full name.
    assert_eq!(code(c.notes_named("b.base")), "store.not_found");
    let (name, ns) = c.notes_named("lib.a.lib.b.base").unwrap();
    assert_eq!((name.as_str(), ns.len()), ("lib.a.lib.b.base", 1));
    // A top-level copy as well: the short name is that one, not ambiguous.
    c.install(&bb, None, "t").unwrap();
    assert_eq!(c.notes_named("b.base").unwrap().0, "lib.b.base");
    assert_eq!(c.notes_named("base").unwrap().0, "lib.b.base");
}
