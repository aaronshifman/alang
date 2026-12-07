//! V7 Task 9: effects travel through export, import and library bundles.

use std::path::Path;

use alang_mcp::tree;
use alang_store::{Codebase, Hash, Kind};
use alang_syntax::Diagnostic;

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))";
const RUN: &str = "(def run (fn (s) (handle (get) (get (k) (k s)) (put (v k) (k unit)))))";
const INCR: &str = "(def incr (fn () (put (+ (get) 1))))";

/// A fresh temporary directory, removed when dropped.
fn temp(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-tree-effects-{tag}-"))
        .tempdir()
        .unwrap()
}

fn export(cb: &Codebase, dir: &Path) {
    tree::Snapshot::of(cb).unwrap().write(dir).unwrap();
}

/// Imports the export at `dir` into a new image at `path`, as `alang import` does.
fn import(dir: &Path, path: &Path) -> Result<Codebase, Vec<Diagnostic>> {
    let sources = tree::read_tree(dir)?;
    let notes = tree::read_notes(dir, &sources)?;
    let locks = tree::read_locks(dir)?;
    let mounts = tree::read_mounts(dir)?;
    tree::define_into(
        path,
        dir,
        mounts,
        sources,
        notes,
        locks,
        tree::ImportOptions::default(),
    )?;
    Ok(Codebase::open(path).unwrap())
}

fn hash(cb: &Codebase, name: &str) -> Hash {
    cb.view(name).unwrap().item.hash
}

#[test]
fn effects_round_trip_through_export_and_import() {
    let d = temp("round-trip");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    cb.define(STATE).unwrap();
    cb.define(INCR).unwrap();
    cb.define(RUN).unwrap();
    cb.note_add("State", "the classic").unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    assert_eq!(
        std::fs::read_to_string(out.join("effects/State.al")).unwrap(),
        format!("{STATE}\n")
    );
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    for n in ["State", "run", "incr"] {
        assert_eq!(hash(&cb, n), hash(&new, n), "{n}");
    }
    let notes = new.notes("State").unwrap();
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].text, "the classic");
    assert!(new.todo().unwrap().is_empty());
}

fn twins(cb: &mut Codebase) {
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
}

#[test]
fn twin_effects_import_with_both_names_and_one_hash() {
    let d = temp("twins");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    twins(&mut cb);
    cb.define("(def f (fn () (handle (a.ask) (b.ask (k) (k 1)))))")
        .unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    assert!(out.join("effects/a/Ask.al").is_file());
    assert!(out.join("effects/b/Ask.al").is_file());
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    assert_eq!(hash(&new, "a.Ask"), hash(&new, "b.Ask"));
    for n in ["a.Ask", "b.Ask", "f"] {
        assert_eq!(hash(&cb, n), hash(&new, n), "{n}");
    }
}

#[test]
fn a_data_type_that_mentions_two_twins_imports() {
    let d = temp("twin-data");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    twins(&mut cb);
    cb.define(BOTH).unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    assert_eq!(hash(&cb, "Both"), hash(&new, "Both"));
}

const BOTH: &str = "(data Both (MkBoth (-> Int (! [a.Ask] Int)) (-> Int (! [b.Ask] Int))))";

#[test]
fn a_data_type_that_an_effect_reaches_and_that_mentions_two_twins_does_not_import() {
    // H25's known limit: import defines the effects, and the data types they reach, in one
    // batch, where a user that mentions two names of one effect is refused.
    let d = temp("twin-user");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    twins(&mut cb);
    cb.define(BOTH).unwrap();
    cb.define("(effect Use (use : (-> Both Int)))").unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    let e = import(&out, &d.path().join("new.alang")).err().unwrap();
    assert_eq!(e[0].code, "store.duplicate_effect", "{e:?}");
}

#[test]
fn a_namespaced_effect_exports_under_its_namespace() {
    let d = temp("namespaced");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    cb.define(&format!("(namespace st)\n{STATE}")).unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    assert_eq!(
        std::fs::read_to_string(out.join("effects/st/State.al")).unwrap(),
        format!("(namespace st)\n{STATE}\n")
    );
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    assert_eq!(hash(&cb, "st.State"), hash(&new, "st.State"));
}

#[test]
fn an_effect_file_must_hold_an_effect() {
    assert!(tree::check_file(Kind::Effect, "State", "effects/State.al", STATE).is_ok());
    let e = tree::check_file(
        Kind::Effect,
        "State",
        "effects/State.al",
        "(data State (MkState Int))",
    )
    .unwrap_err();
    assert_eq!(e[0].code, "import.name_mismatch");
    assert!(e[0].message.contains("`effect`"), "{}", e[0].message);
    let e = tree::check_file(Kind::Data, "State", "types/State.al", STATE).unwrap_err();
    assert_eq!(e[0].code, "import.name_mismatch");
}

#[test]
fn a_bundle_with_an_effect_round_trips_through_disk_and_installs() {
    let d = temp("bundle");
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(&format!("(namespace st)\n{STATE}\n{INCR}"))
        .unwrap();
    dev.note_add("st.State", "the classic").unwrap();
    let b = dev.pack("st", None, Some("1")).unwrap();
    let dir = d.path().join("bundle");
    tree::write_bundle(&b, &dir).unwrap();
    assert!(dir.join("effects/State.al").is_file());
    let back = tree::read_bundle(&dir).unwrap();
    assert_eq!(back.sources, b.sources);
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&back, None, "test").unwrap();
    assert_eq!(hash(&dev, "st.State"), hash(&cb, "lib.st.State"));
    assert_eq!(cb.notes("lib.st.State").unwrap().len(), 1);
    cb.define("(def run (fn (s) (handle (lib.st.incr) (get (k) (k s)) (put (v k) (k unit)))))")
        .unwrap();
}

#[test]
fn data_reached_by_an_effect_keeps_its_constructors_when_it_has_a_twin() {
    // One batch: no user mentions two effects with one hash, so nothing is split.
    let d = temp("data-twin");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    cb.define("(namespace a)\n(data T (MkT Int))").unwrap();
    cb.define(
        "(namespace b)\n(data T (MkT Int))\n(effect E (e : (-> T)))\n(def g (fn () (MkT 1)))",
    )
    .unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    for n in ["a.T", "b.T", "b.E", "b.g"] {
        assert_eq!(hash(&cb, n), hash(&new, n), "{n}");
    }
}

// V8: an effect's laws travel inside its effect file; each conformance row travels as its own
// `(conforms H E L)` law file.

// The same text as crates/alang-store/tests/conforms.rs STORE (test crates share no modules).
const STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
  (law get-get (fn (k) (eq (get k) (get k)))))\n\
(data (List a) (Nil) (Cons a (List a)))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))";

/// Every current name outside std with its kind and hash, as `ls` shows them.
fn listing(cb: &Codebase) -> Vec<(String, Kind, Hash)> {
    let mut v: Vec<(String, Kind, Hash)> = cb
        .ls("")
        .unwrap()
        .into_iter()
        .filter(|i| !i.name.starts_with("lib."))
        .map(|i| (i.name, i.kind, i.hash))
        .collect();
    v.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    v
}

#[test]
fn effect_laws_and_conformances_round_trip_through_export_and_import() {
    let d = temp("conforms");
    let mut cb = Codebase::open(d.path().join("old.alang")).unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let out = d.path().join("tree");
    export(&cb, &out);
    let effect = std::fs::read_to_string(out.join("effects/Store.al")).unwrap();
    assert!(
        effect.contains("(law put-get ") && effect.contains("(law get-get "),
        "{effect}"
    );
    for law in ["put-get", "get-get"] {
        let row = format!("with-memory-store/{law}");
        let file = out
            .join("laws")
            .join(format!("{}.al", tree::encode_component(&row)));
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            format!("(conforms with-memory-store Store {law})\n"),
            "{}",
            file.display()
        );
    }
    let mut laws: Vec<String> = std::fs::read_dir(out.join("laws"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    laws.sort();
    assert_eq!(
        laws,
        [
            "with-memory-store%2Fget-get.al",
            "with-memory-store%2Fput-get.al"
        ]
    );
    let new = import(&out, &d.path().join("new.alang")).unwrap();
    assert_eq!(listing(&cb), listing(&new));
    assert!(new.todo().unwrap().is_empty());
}

#[test]
fn a_conformance_file_names_its_row() {
    let src = "(conforms with-memory-store Store put-get)";
    let shown = "laws/with-memory-store%2Fput-get.al";
    assert!(tree::check_file(Kind::Law, "with-memory-store/put-get", shown, src).is_ok());
    for wrong in ["with-memory-store", "with-memory-store/get-get"] {
        let e = tree::check_file(Kind::Law, wrong, shown, src).unwrap_err();
        assert_eq!(e[0].code, "import.name_mismatch", "{wrong}");
    }
    // A conformance to every law is several rows, so no one file holds it.
    let all = "(conforms with-memory-store Store)";
    let e = tree::check_file(Kind::Law, "with-memory-store", "laws/x.al", all).unwrap_err();
    assert_eq!(e[0].code, "import.name_mismatch");
    let ns = "(namespace geo)\n(conforms with-memory-store Store put-get)";
    assert!(tree::check_file(Kind::Law, "geo.with-memory-store/put-get", shown, ns).is_ok());
    // A bundle writes an effect's laws as rows of their own.
    let law = "(effect-law Store get-get (fn (k) (eq (get k) (get k))))";
    assert!(tree::check_file(Kind::Law, "Store/get-get", "laws/Store%2Fget-get.al", law).is_ok());
    assert!(tree::check_file(Kind::Law, "Store", "laws/Store.al", law).is_err());
}

#[test]
fn a_bundle_with_effect_laws_and_a_conformance_installs_and_checks() {
    let d = temp("conforms-bundle");
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(&format!(
        "(namespace geo)\n{STORE}\n(conforms with-memory-store Store)"
    ))
    .unwrap();
    let b = dev.pack("geo", None, Some("1")).unwrap();
    let dir = d.path().join("bundle");
    tree::write_bundle(&b, &dir).unwrap();
    let back = tree::read_bundle(&dir).unwrap();
    assert_eq!(back.sources, b.sources);
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&back, None, "test").unwrap();
    let names: Vec<String> = cb
        .ls("lib.geo")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    for row in ["lib.geo.Store/put-get", "lib.geo.with-memory-store/put-get"] {
        assert!(names.iter().any(|n| n == row), "{row}: {names:?}");
        assert_eq!(cb.view(row).unwrap().item.kind, Kind::Law, "{row}");
    }
    assert_eq!(
        hash(&dev, "geo.with-memory-store/put-get"),
        hash(&cb, "lib.geo.with-memory-store/put-get")
    );
    let generous = alang_check::CheckConfig {
        time: std::time::Duration::from_secs(60),
        ..alang_check::CheckConfig::default()
    };
    let r = alang_check::check(
        &mut cb,
        &alang_check::Scope::Named("lib.geo.with-memory-store/put-get".into()),
        &generous,
    )
    .unwrap();
    assert_eq!(r.len(), 1, "{r:?}");
    assert_eq!(r[0].status, alang_check::Status::Passed, "{r:?}");
}
