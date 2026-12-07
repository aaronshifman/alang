//! `alang migrate`: copying an image into a new file in the current format, by export and import.
//! Images of format 4 or older (before S1's argument order) are refused with
//! `store.needs_rewrite`, by migrate too, before anything is written: their stored sources call
//! builtins and std in the old order, and no migration rewrites them (S1 spec O-4). So most copy
//! tests run on a current image; the pre-L1 ones on a format-5 image and the pre-N6 ones on a
//! format-6 image, the pre-Y1 ones on a format-7 image (`KEYWORDS_SINCE - 1`) and the pre-N7a
//! ones on a format-8 image (`PRE_N7A`), the pre-LR1 ones on a format-9 image
//! (`LETREC_SINCE - 1`) and the pre-V8 ones on a format-10 image (`PRE_V8`). The late-builtin
//! refusals (`refuse_late_builtins`) run on every migrate, and their images are current ones (or
//! format-8 ones) with names renamed in SQL.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use alang_store::{Codebase, IMAGE_VERSION, Kind, LockState};

const LEGACY: &str = include_str!("../../alang-store/tests/fixtures/legacy-v0.sql");

fn temp(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-migrate-{tag}-"))
        .tempdir()
        .unwrap()
}

/// An image in the format before V3, built from the fixture's SQL dump: refused with
/// `store.needs_rewrite`.
fn legacy_image(dir: &Path) -> PathBuf {
    let p = dir.join("old.alang");
    rusqlite::Connection::open(&p)
        .unwrap()
        .execute_batch(LEGACY)
        .unwrap();
    p
}

fn alang(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_alang"))
        .args(args)
        .output()
        .unwrap()
}

/// The names of the files in `dir`, sorted.
fn files(dir: &Path) -> Vec<String> {
    let mut out: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    out.sort();
    out
}

/// A current image at `dir/old.alang` with what `legacy_image` holds, in current syntax: two data
/// types, four terms (one with `div`, one with `io exn`), a spec, a law and std, a lock on the
/// spec and a note on `geo.area`. Nothing else is left in `dir`.
fn geo_image(dir: &Path) -> PathBuf {
    let p = dir.join("old.alang");
    let db = p.to_str().unwrap();
    let src = dir.join("geo.al");
    std::fs::write(
        &src,
        "(data (geo.Seq a) (geo.End) (geo.More a (geo.Seq a)))\n\
         (data geo.Shape (geo.Circle Int) (geo.Square Int))\n\
         (def geo.area (fn (s) (match s ((geo.Circle r) (* 3 (* r r))) ((geo.Square w) (* w w)))))\n\
         (def geo.total (fn (xs) (match xs ((geo.End) 0) \
           ((geo.More s rest) (+ (geo.area s) (geo.total rest))))))\n\
         (def geo.countdown (fn (n) (if (<= n 0) 0 (geo.countdown (- n 1)))))\n\
         (def geo.main (fn () (println (show (geo.total (geo.More (geo.Square 2) (geo.End)))))))\n\
         (spec geo.area : (-> geo.Shape Int) (prop nonneg (fn (w) (>= (geo.area (geo.Square w)) 0))))\n\
         (law geo.same (fn (x) (eq (geo.area (geo.Square x)) (geo.area (geo.Square x)))))\n",
    )
    .unwrap();
    let note = dir.join("note.txt");
    std::fs::write(&note, "Area in square units.\n").unwrap();
    for args in [
        ["define", "--codebase", db, src.to_str().unwrap()].as_slice(),
        &["lock", "--codebase", db, "geo.area/nonneg"],
        &[
            "note",
            "add",
            "--codebase",
            db,
            "geo.area",
            note.to_str().unwrap(),
        ],
    ] {
        let out = alang(args);
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for f in [&src, &note] {
        std::fs::remove_file(f).unwrap();
    }
    p
}

/// SQL that renames the `kind` name `from` to `to`, with source `src`, in an old image: for a
/// name this alang refuses to define (a later built-in's), defined under another name first.
fn rename_sql(kind: &str, from: &str, to: &str, src: &str) -> String {
    format!(
        "UPDATE names SET name = '{to}', source = '{src}' WHERE kind = '{kind}' AND name = '{from}';\n\
         UPDATE members SET display_name = '{to}', source = '{src}' WHERE display_name = '{from}';\n"
    )
}

#[test]
fn an_old_image_is_refused_with_the_rewrite_hint() {
    let tmp = temp("refused");
    let d = tmp.path();
    let old = legacy_image(d);
    let out = alang(&["eval", "--codebase", old.to_str().unwrap(), "1"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("store.needs_rewrite"), "{err}");
    assert!(
        err.contains(&format!("format 0, now {IMAGE_VERSION}")),
        "{err}"
    );
    assert!(
        err.contains("alang export") && err.contains("alang import"),
        "{err}"
    );
}

#[test]
fn serve_refuses_an_old_image_with_the_rewrite_hint() {
    let tmp = temp("serve-refused");
    let d = tmp.path();
    let old = legacy_image(d);
    let out = alang(&["serve", "--codebase", old.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let first: serde_json::Value =
        serde_json::from_str(err.lines().next().unwrap()).unwrap_or_else(|e| panic!("{e}: {err}"));
    assert_eq!(first["code"], "store.needs_rewrite", "{err}");
    assert!(
        err.contains(&format!("format 0, now {IMAGE_VERSION}")),
        "{err}"
    );
    assert!(
        err.contains("alang export") && err.contains("alang import"),
        "{err}"
    );
}

// A current image: every hash is the same. Re-pointing locks and notes at changed hashes is
// `migrate_repoints_fresh_locks_and_notes_whose_hashes_change`.
#[test]
fn migrate_copies_everything_into_the_new_format() {
    let tmp = temp("copy");
    let d = tmp.path();
    let old = geo_image(d);
    let new = d.join("new.alang");
    let before = std::fs::read(&old).unwrap();
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.starts_with(&format!(
            "migrated 8 names (1 libraries) from {} to {}\n",
            old.display(),
            new.display()
        )),
        "{stdout}"
    );
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "the old file is untouched"
    );
    assert_eq!(
        files(d),
        ["new.alang", "old.alang"],
        "no temporaries are left"
    );

    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    // The same names, with the same sources.
    let names = |c: &Codebase| -> Vec<(Kind, String)> {
        c.ls("")
            .unwrap()
            .into_iter()
            .map(|i| (i.kind, i.name))
            .collect()
    };
    assert_eq!(names(&o), names(&n));
    let olds = o.sources().unwrap();
    assert_eq!(olds.len(), 8);
    for s in &olds {
        match s.kind {
            Kind::Spec => assert_eq!(
                o.spec_source(&s.name).unwrap(),
                n.spec_source(&s.name).unwrap()
            ),
            k => assert_eq!(
                o.stored_source(k, &s.name).unwrap(),
                n.stored_source(k, &s.name).unwrap(),
                "{}",
                s.name
            ),
        }
    }
    // Rows show.
    let ty = |name: &str| {
        n.ls(name)
            .unwrap()
            .into_iter()
            .find(|i| i.name == name)
            .unwrap()
            .type_text
    };
    assert_eq!(ty("geo.countdown"), "(-> Int (! [div] Int))");
    assert_eq!(ty("geo.main"), "(-> Unit (! [io exn] Unit))");
    assert_eq!(ty("geo.total"), "(-> (geo.Seq geo.Shape) Int)");
    // The lock was fresh, so it is still locked, at the same member (the format is the same, so
    // is every hash); the note was fresh, so it is not stale. Their dates and texts carry over.
    let (ol, nl) = (o.locks().unwrap(), n.locks().unwrap());
    assert_eq!(nl.len(), 1, "{nl:?}");
    assert_eq!(nl[0].state, LockState::Locked);
    assert_eq!(
        (&nl[0].name, &nl[0].locked_at, &nl[0].source),
        (&ol[0].name, &ol[0].locked_at, &ol[0].source)
    );
    assert_eq!(nl[0].at, ol[0].at, "the same member");
    let (on, nn) = (o.notes("geo.area").unwrap(), n.notes("geo.area").unwrap());
    assert_eq!(nn.len(), 1);
    assert!(!nn[0].stale);
    assert_eq!(
        (nn[0].id, &nn[0].text, &nn[0].created),
        (on[0].id, &on[0].text, &on[0].created)
    );
    // The library came along with its recorded source and its state.
    let libs = n.libs().unwrap();
    assert_eq!(libs.len(), 1);
    assert_eq!(
        (libs[0].mount.as_str(), libs[0].source.as_str()),
        ("lib.std", "builtin")
    );
    assert_eq!(libs[0].state, n.state_hash("lib.std").unwrap());
    assert_eq!(libs[0].state, o.libs().unwrap()[0].state);
    assert!(n.todo().unwrap().is_empty(), "{:?}", n.todo().unwrap());
    // And the new image works.
    drop(n);
    let out = alang(&[
        "eval",
        "--codebase",
        new.to_str().unwrap(),
        "(geo.area (geo.Square 3))",
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "9 : Int");
}

#[test]
fn migrate_refuses_to_overwrite() {
    let tmp = temp("exists");
    let d = tmp.path();
    let old = geo_image(d);
    let new = d.join("new.alang");
    std::fs::write(&new, b"").unwrap();
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("import.codebase_exists"));
    assert_eq!(std::fs::read(&new).unwrap(), b"");
}

#[test]
fn migrate_needs_an_old_file() {
    let tmp = temp("missing");
    let d = tmp.path();
    let out = alang(&[
        "migrate",
        d.join("nothing.alang").to_str().unwrap(),
        d.join("new.alang").to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cli.no_codebase"));
    assert!(files(d).is_empty());
}

#[test]
fn a_pending_todo_fails_the_migration_and_leaves_nothing_behind() {
    let tmp = temp("todo");
    let d = tmp.path();
    let old = geo_image(d);
    rusqlite::Connection::open(&old)
        .unwrap()
        .execute(
            "INSERT INTO todo (kind, name, reason) VALUES ('term', 'geo.total', 'type.mismatch: x')",
            [],
        )
        .unwrap();
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("export.todo_pending"));
    assert_eq!(files(d), ["old.alang"]);
}

#[test]
fn usage_needs_two_paths() {
    let out = alang(&["migrate", "only-one.alang"]);
    assert_eq!(out.status.code(), Some(2));
}

/// Runs `sql` against the image at `p`.
fn edit(p: &Path, sql: &str) {
    rusqlite::Connection::open(p)
        .unwrap()
        .execute_batch(sql)
        .unwrap();
}

fn migrate_ok(old: &Path, new: &Path) -> String {
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn a_drifted_lock_stays_drifted_and_a_stale_note_stays_stale() {
    let tmp = temp("drifted");
    let d = tmp.path();
    let old = geo_image(d);
    // Both point at another member than the name's current one (geo.total's).
    edit(
        &old,
        "UPDATE locks SET at_hash = (SELECT hash FROM names WHERE name = 'geo.total');
         UPDATE notes SET at_hash = (SELECT hash FROM names WHERE name = 'geo.total');",
    );
    let o = Codebase::open_legacy(&old).unwrap();
    assert_eq!(o.locks().unwrap()[0].state, LockState::Drifted);
    assert!(o.notes("geo.area").unwrap()[0].stale);
    drop(o);
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let n = Codebase::open(&new).unwrap();
    assert_eq!(n.locks().unwrap()[0].state, LockState::Drifted);
    assert!(n.notes("geo.area").unwrap()[0].stale);
}

// A current image: every hash is the same (re-pointing at changed hashes:
// `migrate_repoints_fresh_locks_and_notes_whose_hashes_change`).
#[test]
fn a_fresh_note_inside_a_library_stays_fresh() {
    let tmp = temp("libnote");
    let d = tmp.path();
    let old = geo_image(d);
    edit(
        &old,
        "INSERT INTO notes SELECT 'term', 'lib.std.version', 1, 'The version.', \
         '2026-11-24T21:51:33Z', hash, idx FROM names WHERE name = 'lib.std.version';
         INSERT INTO notes SELECT 'term', 'lib.std.version', 2, 'Old.', \
         '2026-11-24T21:51:33Z', hash, idx FROM names WHERE name = 'geo.total';
         INSERT INTO note_seq VALUES ('term', 'lib.std.version', 3);",
    );
    let o = Codebase::open_legacy(&old).unwrap();
    let on = o.notes("lib.std.version").unwrap();
    assert_eq!((on[0].stale, on[1].stale), (false, true));
    drop(o);
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let n = Codebase::open(&new).unwrap();
    let nn = n.notes("lib.std.version").unwrap();
    assert_eq!((nn[0].stale, nn[1].stale), (false, true), "{nn:?}");
}

/// Every file under `dir`, by relative path, with each 64-digit hex hash replaced by `#`.
fn tree_modulo_hashes(dir: &Path) -> Vec<(String, String)> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(String, String)>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                walk(root, &p, out);
            } else {
                let rel = p.strip_prefix(root).unwrap().to_string_lossy().into_owned();
                out.push((rel, normalise(&std::fs::read_to_string(&p).unwrap())));
            }
        }
    }
    fn normalise(s: &str) -> String {
        let b = s.as_bytes();
        let mut out = String::new();
        let mut i = 0;
        while i < b.len() {
            let run = b[i..]
                .iter()
                .take_while(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(c))
                .count();
            if run == 64 {
                out.push('#');
                i += 64;
            } else if run > 0 {
                out.push_str(&s[i..i + run]);
                i += run;
            } else {
                let c = s[i..].chars().next().unwrap();
                out.push(c);
                i += c.len_utf8();
            }
        }
        out
    }
    let mut out = Vec::new();
    walk(dir, dir, &mut out);
    out.sort();
    out
}

#[test]
fn the_migrated_export_equals_the_old_export_modulo_hashes() {
    let tmp = temp("diff");
    let d = tmp.path();
    let old = geo_image(d);
    let new = d.join("new.alang");
    let out = migrate_ok(&old, &new);
    assert!(!out.contains("\ntodo "), "{out}");
    let new_tree = d.join("new-tree");
    let o = alang(&[
        "export",
        "--codebase",
        new.to_str().unwrap(),
        new_tree.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    // Migrate exports the old image by this same code path.
    let old_tree = d.join("old-tree");
    let cb = Codebase::open_legacy(&old).unwrap();
    alang_mcp::tree::Snapshot::of(&cb)
        .unwrap()
        .write(&old_tree)
        .unwrap();
    let (a, b) = (tree_modulo_hashes(&old_tree), tree_modulo_hashes(&new_tree));
    assert!(a.iter().any(|(p, _)| p == "locks.txt"), "{a:?}");
    assert!(a.iter().any(|(p, _)| p.ends_with("lib.toml")), "{a:?}");
    assert_eq!(a, b);
}

#[test]
fn migrate_will_not_touch_an_existing_work_directory() {
    let tmp = temp("workdir");
    let d = tmp.path();
    let old = geo_image(d);
    let new = d.join("new.alang");
    let work = d.join("new.alang.migrate");
    std::fs::create_dir(&work).unwrap();
    std::fs::write(work.join("mine.txt"), b"user data").unwrap();
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("export.io") && err.contains("new.alang.migrate"),
        "{err}"
    );
    assert_eq!(std::fs::read(work.join("mine.txt")).unwrap(), b"user data");
    assert_eq!(files(d), ["new.alang.migrate", "old.alang"]);
}

#[test]
fn import_reports_what_it_put_in_todo() {
    let tmp = temp("import-todo");
    let d = tmp.path();
    let db = d.join("a.alang");
    let src = d.join("a.al");
    std::fs::write(&src, "(def x 1)\n").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        db.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let tree = d.join("tree");
    let o = alang(&[
        "export",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    std::fs::create_dir_all(tree.join("laws")).unwrap();
    std::fs::write(
        tree.join("laws/loud.al"),
        "(law loud (fn (x) (let ((u (println \"c\"))) (eq x x))))\n",
    )
    .unwrap();
    let b = d.join("b.alang");
    let o = alang(&[
        "import",
        "--codebase",
        b.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert!(out.contains("x : Int\n"), "{out}");
    assert!(
        out.contains("todo law loud: spec.effectful_property"),
        "{out}"
    );
}

/// The documented recovery for an export from before S1: the export carries the old std at
/// `libs/lib/std` (marker 1). Re-marking only the top refuses it; editing the sources, re-marking
/// the top and deleting `libs/lib/std` imports, and the new image gets the builtin std.
#[test]
fn a_pre_s1_export_imports_after_the_documented_steps() {
    let tmp = temp("pre-s1");
    let d = tmp.path();
    let db = d.join("a.alang");
    let src = d.join("a.al");
    std::fs::write(&src, "(def f (fn (xs) (take 1 xs)))\n").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        db.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let tree = d.join("tree");
    let o = alang(&[
        "export",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    // What an alang from before S1 would have written.
    let std_dir = tree.join("libs/lib/std");
    assert!(std_dir.join(".alang-export").is_file());
    std::fs::write(tree.join(".alang-export"), "alang-export 1\n").unwrap();
    std::fs::write(std_dir.join(".alang-export"), "alang-export 1\n").unwrap();
    let f = tree.join("terms/f.al");
    let current = std::fs::read_to_string(&f).unwrap();
    assert!(current.contains("(take 1 xs)"), "{current}");
    std::fs::write(&f, current.replace("(take 1 xs)", "(take xs 1)")).unwrap();
    let import = |name: &str| {
        let b = d.join(name);
        (
            alang(&[
                "import",
                "--codebase",
                b.to_str().unwrap(),
                tree.to_str().unwrap(),
            ]),
            b,
        )
    };
    let (o, b) = import("b.alang");
    let err = String::from_utf8_lossy(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{err}");
    assert!(err.contains("import.needs_rewrite"), "{err}");
    assert!(
        err.contains(&format!("`{}` was exported", tree.display())),
        "{err}"
    );
    assert!(err.contains("libs/lib/std"), "{err}");
    assert!(!b.exists());
    // Re-marking only the top leaves the old std, which is refused, not silently installed.
    std::fs::write(&f, current).unwrap();
    std::fs::write(tree.join(".alang-export"), "alang-export 2\n").unwrap();
    let (o, b) = import("c.alang");
    let err = String::from_utf8_lossy(&o.stderr);
    assert_eq!(o.status.code(), Some(1), "{err}");
    assert!(err.contains("import.needs_rewrite"), "{err}");
    assert!(
        err.contains(&format!("`{}` was exported", std_dir.display())),
        "{err}"
    );
    assert!(err.contains("delete this directory"), "{err}");
    assert!(!b.exists());
    // Deleting the old std: the new image gets the builtin one.
    std::fs::remove_dir_all(&std_dir).unwrap();
    let (o, b) = import("d.alang");
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let b = b.to_str().unwrap();
    let o = alang(&["lib", "ls", "--codebase", b]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(
        out.starts_with("lib.std std 0.11.0 ") && out.ends_with(" builtin\n"),
        "{out}"
    );
    assert_eq!(out.lines().count(), 1, "{out}");
    let o = alang(&["eval", "--codebase", b, "(f (Cons 1 (Cons 2 (Nil))))"]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(out.starts_with("(Cons 1 (Nil))"), "{out}");
    let o = alang(&["eval", "--codebase", b, "lib.std.version"]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(out.starts_with("\"0.11.0\""), "{out}");
}

/// The documented recovery for a pre-S1 export with a library bundle: `outer` (bundling `bits`
/// at `outer.lib.bits`) is used from user code. After editing and re-marking both bundles, the
/// import refuses each with `lib.state_mismatch`, innermost first, naming the hash its contents
/// now have; setting `state` to it (in the bundle's `lib.toml` and, for `bits`, in `outer`'s
/// `[deps.bits]` entry) imports.
#[test]
fn a_pre_s1_export_with_a_library_imports_after_the_documented_steps() {
    let tmp = temp("pre-s1-lib");
    let d = tmp.path();
    let p = |name: &str| d.join(name).to_str().unwrap().to_string();
    let write = |name: &str, text: &str| {
        std::fs::write(d.join(name), text).unwrap();
        p(name)
    };
    let ok = |args: &[&str]| {
        let o = alang(args);
        assert!(
            o.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        String::from_utf8_lossy(&o.stdout).into_owned()
    };
    let one = write("one.al", "(def one 1)\n");
    let bits = write(
        "bits.al",
        "(namespace bits)\n(def dbl (fn (x) (shift-left 1 x)))\n",
    );
    ok(&["define", "--codebase", &p("bits.alang"), &bits]);
    let bits_bundle = p("bits");
    ok(&[
        "lib",
        "pack",
        "--codebase",
        &p("bits.alang"),
        "bits",
        &bits_bundle,
        "--version",
        "1.0.0",
    ]);
    let outer = write(
        "outer.al",
        "(namespace outer)\n(def quad (fn (x) (lib.bits.dbl (lib.bits.dbl x))))\n",
    );
    let dev = p("outer.alang");
    ok(&["define", "--codebase", &dev, &one]);
    ok(&[
        "lib",
        "install",
        "--codebase",
        &dev,
        &bits_bundle,
        "--as",
        "outer.lib.bits",
    ]);
    ok(&["define", "--codebase", &dev, &outer]);
    let outer_bundle = p("outer");
    ok(&[
        "lib",
        "pack",
        "--codebase",
        &dev,
        "outer",
        &outer_bundle,
        "--version",
        "0.1.0",
    ]);
    let user = p("user.alang");
    let h = write("h.al", "(def h (fn (x) (+ 1 (lib.outer.quad x))))\n");
    ok(&["define", "--codebase", &user, &one]);
    ok(&["lib", "install", "--codebase", &user, &outer_bundle]);
    ok(&["define", "--codebase", &user, &h]);
    let tree = d.join("tree");
    ok(&["export", "--codebase", &user, tree.to_str().unwrap()]);

    // What an alang from before S1 would have written: old markers, `dbl` in the old order, and
    // the states that alang hashed.
    let outer_dir = tree.join("libs/lib/outer");
    let bits_dir = outer_dir.join("lib/bits");
    let std_dir = tree.join("libs/lib/std");
    for dir in [&tree, &std_dir, &outer_dir, &bits_dir] {
        std::fs::write(dir.join(".alang-export"), "alang-export 1\n").unwrap();
    }
    let dbl = bits_dir.join("terms/dbl.al");
    let current = std::fs::read_to_string(&dbl).unwrap();
    assert!(current.contains("(shift-left 1 x)"), "{current}");
    std::fs::write(
        &dbl,
        current.replace("(shift-left 1 x)", "(shift-left x 1)"),
    )
    .unwrap();
    let state_line = |toml: &str| -> String {
        let l = toml.lines().find(|l| l.starts_with("state = ")).unwrap();
        l.trim_start_matches("state = ")
            .trim_matches('"')
            .to_string()
    };
    let outer_toml = outer_dir.join("lib.toml");
    let bits_toml = bits_dir.join("lib.toml");
    let outer_state = state_line(&std::fs::read_to_string(&outer_toml).unwrap());
    let bits_state = state_line(&std::fs::read_to_string(&bits_toml).unwrap());
    let (old_outer, old_bits) = ("1".repeat(64), "2".repeat(64));
    let restate = |path: &Path, from: &str, to: &str| {
        let t = std::fs::read_to_string(path).unwrap();
        assert!(t.contains(from), "{t}");
        std::fs::write(path, t.replace(from, to)).unwrap();
    };
    restate(&outer_toml, &outer_state, &old_outer);
    restate(&outer_toml, &bits_state, &old_bits);
    restate(&bits_toml, &bits_state, &old_bits);

    let import = |name: &str| {
        let b = d.join(name);
        let o = alang(&[
            "import",
            "--codebase",
            b.to_str().unwrap(),
            tree.to_str().unwrap(),
        ]);
        let err = String::from_utf8_lossy(&o.stderr).into_owned();
        if !o.status.success() {
            assert_eq!(o.status.code(), Some(1), "{err}");
            assert!(!b.exists());
        }
        (o.status.success(), err, b)
    };
    // The documented steps: the top's sources need no edit; re-mark it and delete the old std.
    std::fs::write(tree.join(".alang-export"), "alang-export 2\n").unwrap();
    std::fs::remove_dir_all(&std_dir).unwrap();
    let (_, err, _) = import("a.alang");
    assert!(err.contains("import.needs_rewrite"), "{err}");
    assert!(
        err.contains(&format!("`{}` was exported", outer_dir.display())),
        "{err}"
    );
    assert!(err.contains("[deps.NAME]"), "{err}");
    // Edit and re-mark the bundles.
    std::fs::write(&dbl, &current).unwrap();
    for dir in [&outer_dir, &bits_dir] {
        std::fs::write(dir.join(".alang-export"), "alang-export 2\n").unwrap();
    }
    // Each refusal names the hash to record, innermost first.
    let reported = |err: &str| -> String {
        let at = err.find("but its contents hash to ").unwrap() + "but its contents hash to ".len();
        err[at..at + 64].to_string()
    };
    let (_, err, _) = import("b.alang");
    assert!(
        err.contains("lib.state_mismatch") && err.contains("`bits` 1.0.0"),
        "{err}"
    );
    let new_bits = reported(&err);
    assert_eq!(new_bits, bits_state);
    restate(&bits_toml, &old_bits, &new_bits);
    restate(&outer_toml, &old_bits, &new_bits);
    let (_, err, _) = import("c.alang");
    assert!(
        err.contains("lib.state_mismatch") && err.contains("`outer` 0.1.0"),
        "{err}"
    );
    let new_outer = reported(&err);
    assert_eq!(new_outer, outer_state);
    restate(&outer_toml, &old_outer, &new_outer);
    let (imported, err, b) = import("e.alang");
    assert!(imported, "{err}");
    let b = b.to_str().unwrap();
    let out = ok(&["lib", "ls", "--codebase", b]);
    let mounts: Vec<&str> = out.lines().map(|l| l.split(' ').next().unwrap()).collect();
    assert_eq!(
        mounts,
        ["lib.outer", "lib.outer.lib.bits", "lib.std"],
        "{out}"
    );
    assert!(
        out.contains("lib.std std 0.11.0 ") && out.ends_with(" builtin\n"),
        "{out}"
    );
    assert!(ok(&["eval", "--codebase", b, "(h 1)"]).starts_with("5 "));
    assert!(ok(&["eval", "--codebase", b, "lib.std.version"]).starts_with("\"0.11.0\""));
}

#[test]
fn a_current_image_with_an_assumption_and_a_pure_user_migrates() {
    let tmp = temp("assume");
    let dir = tmp.path();
    let old = dir.join("old.alang");
    {
        let mut c = Codebase::open(&old).unwrap();
        c.define(
            "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n\
             (def use-down : (-> Int (! [] Int)) (fn (n) (+ 1 (down n))))",
        )
        .unwrap();
    }
    let new = dir.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    // The old image has no std; the new one gets the builtin std, with its own assumptions.
    let mine: Vec<String> = c
        .assumptions()
        .unwrap()
        .into_iter()
        .map(|a| a.name)
        .filter(|n| !n.starts_with("lib.std."))
        .collect();
    assert_eq!(mine, ["down"]);
}

/// The guide's own `List` is structurally std's `List`, so it shares that type's member. An
/// image that passes one to a std function migrates: the import checks the user's `List` as
/// std's type, as the image did (std's names are the library's, user code prints its own).
#[test]
fn a_users_list_shared_with_std_migrates() {
    let tmp = temp("shared-list");
    let d = tmp.path();
    let old = d.join("old.alang");
    let o = old.to_str().unwrap();
    let a = d.join("a.al");
    std::fs::write(&a, "(data (List a) (Nil) (Cons a (List a)))\n").unwrap();
    let b = d.join("b.al");
    std::fs::write(
        &b,
        "(def four (lib.std.list.length (Cons 1 (Cons 2 (Nil)))))\n",
    )
    .unwrap();
    for f in [&a, &b] {
        let out = alang(&["define", "--codebase", o, f.to_str().unwrap()]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    assert_eq!(
        c.view("lib.std.list.length").unwrap().item.type_text,
        "(forall (a) (-> (List a) Int))"
    );
    let out = alang(&["eval", "--codebase", new.to_str().unwrap(), "four"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "2 : Int");
}

#[test]
fn twin_effects_and_a_user_of_both_survive_migrate() {
    // V7 Task 9: structurally identical effects share a member and keep both names. The image is
    // current: migrate accepts it and copies it, as for any other current image.
    let tmp = temp("twin-effects");
    let dir = tmp.path();
    let old = dir.join("old.alang");
    let hashes = |c: &Codebase| -> Vec<String> {
        ["a.Ask", "b.Ask", "f"]
            .iter()
            .map(|n| c.view(n).unwrap().item.hash.to_string())
            .collect()
    };
    let before = {
        let mut c = Codebase::open(&old).unwrap();
        c.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
            .unwrap();
        c.define("(namespace b)\n(effect Ask (ask : (-> Int)))")
            .unwrap();
        c.define("(def f (fn () (handle (a.ask) (b.ask (k) (k 1)))))")
            .unwrap();
        hashes(&c)
    };
    assert_eq!(before[0], before[1], "one member");
    let new = dir.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    assert_eq!(hashes(&c), before);
}

const LEGACY_V1: &str = include_str!("../../alang-store/tests/fixtures/legacy-v1.sql");

/// Every current name of `kind`, with its member.
fn names_of(c: &Codebase, kind: Kind) -> Vec<(String, String, u32)> {
    c.ls("")
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == kind)
        .map(|i| (i.name, i.hash.to_string(), i.idx))
        .collect()
}

#[test]
fn migrate_refuses_every_image_from_before_s1() {
    // S1 (spec O-4): a format-4-or-older image's sources call builtins and std in the old argument
    // order, and migrate would copy them unchanged, so it refuses them before writing anything.
    // Formats 0 and 1 from the fixtures' dumps, 2 to 4 restamped from a current image.
    for f in 0..=4 {
        let tmp = temp(&format!("before-s1-v{f}"));
        let d = tmp.path();
        let old = match f {
            0 | 1 => {
                let p = d.join("old.alang");
                let dump = if f == 0 { LEGACY } else { LEGACY_V1 };
                rusqlite::Connection::open(&p)
                    .unwrap()
                    .execute_batch(dump)
                    .unwrap();
                p
            }
            _ => old_image_with(d, f, "", ""),
        };
        let tag = format!("format {f}");
        let before = std::fs::read(&old).unwrap();
        let new = d.join("new.alang");
        let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{tag}: {err}");
        assert!(err.contains("store.needs_rewrite"), "{tag}: {err}");
        assert!(!new.exists(), "{tag}: NEW doesn't exist");
        assert!(
            !d.join("new.alang.migrate").exists(),
            "{tag}: no work directory is left"
        );
        assert_eq!(
            std::fs::read(&old).unwrap(),
            before,
            "{tag}: OLD is untouched"
        );
    }
}

#[test]
fn a_reserved_name_is_named_by_migrate() {
    // `handle` is a keyword since V7. A term group's bytes don't contain its name, so renaming in
    // SQL gives the image for `(def handle 1)` that a word reserved later would leave behind; it
    // keeps `db::unparsable` and `OLDER_ALANG_HINT` covered.
    let tmp = temp("reserved");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "",
        "UPDATE names SET name = 'handle', source = '(def handle 1)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'handle', source = '(def handle 1)' WHERE display_name = 'side';",
    );
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("parse.reserved_word") && err.contains("handle"),
        "{err}"
    );
    // Not an internal error: it names the definition and what to do about it.
    assert!(!err.contains("\"internal\""), "{err}");
    assert!(err.contains("stored term `handle`"), "{err}");
    assert!(err.contains(alang_store::OLDER_ALANG_HINT), "{err}");
    assert!(!new.exists(), "a failed migrate leaves no new image");
    assert_eq!(files(d), ["old.alang"], "no temporaries are left");
}

#[test]
fn migrate_refuses_an_image_from_a_newer_alang() {
    let tmp = temp("newer");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "",
        &format!("PRAGMA user_version = {};", IMAGE_VERSION + 1),
    );
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(files(d), ["old.alang"], "a failed migrate leaves nothing");
    let err = String::from_utf8_lossy(&out.stderr);
    let ds: Vec<serde_json::Value> = err
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect();
    assert_eq!(ds[0]["code"], "store.newer_image", "{ds:?}");
    let msg = ds[0]["message"].as_str().unwrap();
    let (newer, up_to) = (
        format!("format {}", IMAGE_VERSION + 1),
        format!("up to {IMAGE_VERSION}"),
    );
    assert!(msg.contains(&newer) && msg.contains(&up_to), "{msg}");
}

/// The first image format whose images hold the tls prelude group (TlsError, N6).
const TLS_GROUP_FROM: i64 = 7;

/// The format before N7a's (9, its builtins `catch-fault`, `within` and `real-path`): Y1's.
const PRE_N7A: i64 = alang_store::KEYWORDS_SINCE;

/// An image at `dir/old.alang` stamped with format `format`: a current image with a data type, a
/// term using it, a namespaced term, a spec and a law, besides std, and `extra` defined too; `sql`
/// runs on it afterwards. At `IMAGE_VERSION` the stamp is a no-op. Below it, std is removed: the
/// embedded std is this alang's, which an older image's std is not. It may use TlsError or
/// NetError (std.net) where an image from before `TLS_GROUP_FROM` could not, so stripping a group
/// under it would leave a dangling reference, and it may call built-ins (such as `within`) that a
/// format-8 or older image's names may clash with. Below `TLS_GROUP_FROM` (before N6) the tls
/// prelude group (TlsError) is removed too, and at format 3 (before N4) the net prelude group
/// (NetError) as well, tls first since TlsError's `TlsNet` refers to NetError.
fn old_image_with(dir: &Path, format: i64, extra: &str, sql: &str) -> PathBuf {
    let p = dir.join("old.alang");
    let src = dir.join("v2.al");
    std::fs::write(
        &src,
        format!(
            "(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) (* 3 (* r r))) ((Square w) (* w w)))))\n\
         (def side 2)\n(def other 3)\n\
         (def geo.grow (fn (x) (+ x 1)))\n\
         (spec area : (-> Shape Int) (prop non-neg (fn (w) (>= (area (Square w)) 0))))\n\
         (law square-sym (fn (x) (eq (area (Square x)) (area (Square (- 0 x))))))\n\
         {extra}\n"
        ),
    )
    .unwrap();
    let out = alang(&[
        "define",
        "--codebase",
        p.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::remove_file(&src).unwrap();
    // The embedded std is this alang's, not an older image's: it may use TlsError (std.net and
    // std.http, after N6's Tasks 8-10), so it goes before the tls group is stripped below.
    if format < IMAGE_VERSION {
        let out = alang(&[
            "lib",
            "remove",
            "--codebase",
            p.to_str().unwrap(),
            "lib.std",
        ]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let c = rusqlite::Connection::open(&p).unwrap();
    c.execute_batch(&format!("PRAGMA user_version = {format};"))
        .unwrap();
    if format < TLS_GROUP_FROM {
        strip_prelude_group(&c, alang_store::tls_prelude_hash(), "TlsError");
    }
    if format == 3 {
        strip_prelude_group(&c, alang_store::net_prelude_hash(), "NetError");
    }
    c.execute_batch(sql).unwrap();
    p
}

/// Deletes the prelude group `hash` (holding `ty`) from the image open as `c`, as an image
/// written before that group existed lacks it. Such an image has nothing that refers to it: if a
/// current name did, deleting the group would make an image no alang wrote (migrate fails on the
/// missing group).
fn strip_prelude_group(c: &rusqlite::Connection, hash: alang_store::Hash, ty: &str) {
    let g = hash.0.to_vec();
    let users: Vec<String> = c
        .prepare(
            "SELECT n.name FROM deps d JOIN names n ON n.hash = d.from_hash \
             AND n.idx = d.from_idx WHERE d.to_hash = ?1",
        )
        .unwrap()
        .query_map([&g], |r| r.get(0))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert!(users.is_empty(), "these names use {ty}: {users:?}");
    for t in ["members", "groups"] {
        c.execute(&format!("DELETE FROM {t} WHERE hash = ?1"), [&g])
            .unwrap();
    }
}

#[test]
fn migrate_refuses_names_that_are_now_net_builtins() {
    // N4 plan A16: `tcp-read` and `tcp-accept` are now built-ins, `Conn` and `Listener` built-in
    // types, and `NetError` with its constructors `Closed` and `Busy` prelude names. So a
    // top-level term, effect operation, type or constructor with one of these names clashes, and
    // a namespaced name ending in one (`geo.Listener`, `geo.Busy`) is reserved. This alang
    // refuses them all, so they are defined under other names and renamed in SQL (a group's
    // bytes hold its constructors' and operations' names but not its own name).
    let tmp = temp("net-builtins");
    let d = tmp.path();
    let sql = [
        rename_sql("term", "side", "tcp-read", "(def tcp-read 2)"),
        rename_sql("data", "Cone", "Conn", "(data Conn (Cn Int))"),
        rename_sql("data", "NetErrox", "NetError", "(data NetError (Nx Int))"),
        rename_sql(
            "data",
            "geo.Listenex",
            "geo.Listener",
            "(data geo.Listener (Lx Int))",
        ),
    ]
    .concat();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(data Cone (Cn Int))\n(data Door (Clozed))\n(data geo.Lock (Bizy))\n\
         (data NetErrox (Nx Int))\n(data geo.Listenex (Lx Int))\n\
         (effect Srv (tcp-accxpt : (-> Unit)))",
        &sql,
    );
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "data", "Door", b"Clozed", b"Closed");
    patch_group(&c, "data", "geo.Lock", b"Bizy", b"Busy");
    patch_group(&c, "effect", "Srv", b"tcp-accxpt", b"tcp-accept");
    drop(c);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define type `Conn`, constructor `Closed` of `Door`, type `NetError`, \
             type `geo.Listener` (ends in `Listener`), \
             constructor `geo.Busy` of `geo.Lock` (ends in `Busy`), term `tcp-read`, \
             operation `tcp-accept` of `Srv`, \
             which are now built-in or prelude names, or end in one"
        ),
        "{msg}"
    );
    assert!(!d.join("new.alang").exists(), "NEW doesn't exist");
}

#[test]
fn migrate_names_a_single_prelude_constructor_clash_as_a_prelude_name() {
    let tmp = temp("net-ctor");
    let d = tmp.path();
    let old = old_image_with(d, IMAGE_VERSION, "(data Door (Clozed))", "");
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "data", "Door", b"Clozed", b"Closed");
    drop(c);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains("define constructor `Closed` of `Door`, which is now a prelude name"),
        "{msg}"
    );
}

/// How many `members` and `groups` rows of the tls prelude group the image at `p` holds.
fn tls_group_rows(p: &Path) -> i64 {
    let tls = alang_store::tls_prelude_hash().0.to_vec();
    let c = rusqlite::Connection::open(p).unwrap();
    ["members", "groups"]
        .iter()
        .map(|t| {
            c.query_row(
                &format!("SELECT COUNT(*) FROM {t} WHERE hash = ?1"),
                [&tls],
                |r| r.get::<_, i64>(0),
            )
            .unwrap()
        })
        .sum()
}

#[test]
fn a_format_6_image_migrates_with_every_hash_unchanged() {
    // N6 adds the tls prelude group (TlsError) in its own group, so no existing hash moves: a
    // format-6 image (before N6) migrates with every user name at its old member.
    let tmp = temp("v6");
    let d = tmp.path();
    let old = old_image_with(d, 6, "", "");
    assert_eq!(tls_group_rows(&old), 0);
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    // The fixture drops std (see `old_image_with`); NEW gains this alang's.
    let user = |c: &Codebase, kind| -> Vec<(String, String, u32)> {
        names_of(c, kind)
            .into_iter()
            .filter(|(name, _, _)| !name.starts_with("lib."))
            .collect()
    };
    for kind in Kind::ALL {
        assert_eq!(
            user(&o, kind),
            user(&n, kind),
            "{kind:?} names and hashes survive"
        );
    }
    for name in ["area", "geo.grow"] {
        assert!(names_of(&n, Kind::Term).iter().any(|(n, _, _)| n == name));
    }
    assert!(
        names_of(&n, Kind::Term)
            .iter()
            .any(|(n, _, _)| n.starts_with("lib.std.")),
        "NEW has std"
    );
    // NEW has the tls prelude group; OLD is untouched.
    let g = n.data_group(&alang_store::tls_prelude_hash()).unwrap();
    assert_eq!(g.len(), 1);
    assert_eq!(g[0].ctors.len(), 6);
    assert_eq!(tls_group_rows(&old), 0);
}

#[test]
fn migrate_refuses_names_that_are_now_tls_builtins() {
    // N6: `tls-read` is now a built-in, `TlsConn` a built-in type, and TlsError's constructors
    // `Expired` and `Handshake` prelude names. So a top-level term or type with one of these
    // names, or a constructor named like one, clashes, and a namespaced name ending in one
    // (`geo.Handshake`) is reserved. This alang refuses them all, so they are defined under other
    // names and renamed or patched in SQL.
    let tmp = temp("tls-builtins");
    let d = tmp.path();
    let sql = [
        rename_sql("term", "side", "tls-read", "(def tls-read 2)"),
        rename_sql("data", "TlsConx", "TlsConn", "(data TlsConn (Tc Int))"),
    ]
    .concat();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(data TlsConx (Tc Int))\n(data Card (Expirex))\n(data geo.Grip (Handshakx String))",
        &sql,
    );
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "data", "Card", b"Expirex", b"Expired");
    patch_group(&c, "data", "geo.Grip", b"Handshakx", b"Handshake");
    drop(c);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define constructor `Expired` of `Card`, type `TlsConn`, \
             constructor `geo.Handshake` of `geo.Grip` (ends in `Handshake`), term `tls-read`, \
             which are now built-in or prelude names, or end in one"
        ),
        "{msg}"
    );
    assert!(!d.join("new.alang").exists(), "NEW doesn't exist");
}

#[test]
fn opening_a_format_6_image_needs_migration() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = temp("v6-open");
    let d = tmp.path();
    let old = old_image_with(d, 6, "", "");
    let before = std::fs::read(&old).unwrap();
    let e = Codebase::open(&old)
        .err()
        .expect("a format-6 image is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(
        e.message
            .contains(&format!("format 6, now {IMAGE_VERSION}")),
        "{}",
        e.message
    );
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "refusing writes nothing (the tls group is not installed)"
    );
    assert_eq!(tls_group_rows(&old), 0);
    // Read-only, it is refused the same way before anything is written, not with an internal
    // SQLite error from installing the tls prelude group.
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o444)).unwrap();
    let writable = std::fs::OpenOptions::new().write(true).open(&old).is_ok();
    if writable {
        eprintln!("note: running as root, so the read-only open is not tested");
    } else {
        let e = Codebase::open(&old)
            .err()
            .expect("a format-6 image is refused");
        assert_eq!(e.code, "store.needs_migration", "{e:?}");
    }
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o644)).unwrap();
}

#[test]
fn opening_an_image_from_before_y1_needs_migration() {
    let format = alang_store::KEYWORDS_SINCE - 1;
    let tmp = temp("pre-y1-open");
    let d = tmp.path();
    let old = old_image_with(d, format, "", "");
    let before = std::fs::read(&old).unwrap();
    let e = Codebase::open(&old)
        .err()
        .expect("an image from before Y1 is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(
        e.message
            .contains(&format!("format {format}, now {IMAGE_VERSION}")),
        "{}",
        e.message
    );
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "refusing writes nothing"
    );
    migrate_ok(&old, &d.join("new.alang"));
}

#[test]
fn migrate_refuses_names_that_are_now_catch_builtins() {
    // N7a: `catch-fault` and `within` are now built-ins. So a top-level term with one of these
    // names clashes, and a namespaced name ending in one (`geo.within`) is reserved. This alang
    // refuses them all, so they are defined under other names and renamed in SQL.
    let tmp = temp("catch-builtins");
    let d = tmp.path();
    let sql = [
        rename_sql("term", "side", "catch-fault", "(def catch-fault 2)"),
        rename_sql("term", "other", "within", "(def within 3)"),
        rename_sql("term", "geo.withix", "geo.within", "(def geo.within 4)"),
    ]
    .concat();
    // The format before N7a.
    let old = old_image_with(d, PRE_N7A, "(def geo.withix 4)", &sql);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define term `catch-fault`, term `geo.within` (ends in `within`), term `within`, \
             which are now built-ins, or end in one"
        ),
        "{msg}"
    );
    assert!(!d.join("new.alang").exists(), "NEW doesn't exist");
}

#[test]
fn migrate_refuses_names_that_are_now_real_path() {
    // N7a (its format still): `real-path` is now a built-in too, so a user `real-path` clashes
    // and `geo.real-path` is reserved, as for catch-fault and within.
    let tmp = temp("real-path-builtin");
    let d = tmp.path();
    let sql = [
        rename_sql("term", "side", "real-path", "(def real-path 2)"),
        rename_sql(
            "term",
            "geo.realx",
            "geo.real-path",
            "(def geo.real-path 4)",
        ),
    ]
    .concat();
    // The format before N7a.
    let old = old_image_with(d, PRE_N7A, "(def geo.realx 4)", &sql);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define term `geo.real-path` (ends in `real-path`), term `real-path`, \
             which are now built-ins, or end in one"
        ),
        "{msg}"
    );
    assert!(!d.join("new.alang").exists(), "NEW doesn't exist");
}

#[test]
fn opening_an_image_from_before_n7a_needs_migration() {
    let format = PRE_N7A;
    let tmp = temp("pre-n7a-open");
    let d = tmp.path();
    let old = old_image_with(d, format, "", "");
    let before = std::fs::read(&old).unwrap();
    let e = Codebase::open(&old)
        .err()
        .expect("an image from before N7a is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(
        e.message
            .contains(&format!("format {format}, now {IMAGE_VERSION}")),
        "{}",
        e.message
    );
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "refusing writes nothing"
    );
    // An image from before N7a already has the tls prelude group, and migrates.
    assert!(tls_group_rows(&old) > 0);
    migrate_ok(&old, &d.join("new.alang"));
}

#[test]
fn opening_an_image_from_before_s1_needs_a_rewrite() {
    use std::os::unix::fs::PermissionsExt;
    for f in 1..=4 {
        let tmp = temp(&format!("v{f}-open"));
        let d = tmp.path();
        let old = old_image_with(d, f, "", "");
        let before = std::fs::read(&old).unwrap();
        let e = Codebase::open(&old)
            .err()
            .expect("an image from before S1 is refused");
        assert_eq!(e.code, "store.needs_rewrite");
        assert!(
            e.message
                .contains(&format!("format {f}, now {IMAGE_VERSION}")),
            "{}",
            e.message
        );
        assert_eq!(
            std::fs::read(&old).unwrap(),
            before,
            "refusing writes nothing"
        );
        // Read-only, it is refused the same way before anything is written, not with an
        // internal SQLite error from installing the net prelude group.
        std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o444)).unwrap();
        let writable = std::fs::OpenOptions::new().write(true).open(&old).is_ok();
        if writable {
            eprintln!("note: running as root, so the read-only open is not tested");
        } else {
            let e = Codebase::open(&old)
                .err()
                .expect("an image from before S1 is refused");
            assert_eq!(e.code, "store.needs_rewrite", "{e:?}");
        }
        std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o644)).unwrap();
    }
}

#[test]
fn migrate_refuses_an_image_whose_names_are_now_builtins() {
    // B1 spec §11: `round` and `bit-and` are now built-ins. The term groups' bytes don't contain
    // their names, so renaming in SQL gives the image an older alang would have made.
    let tmp = temp("builtins");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "",
        "UPDATE names SET name = 'round', source = '(def round 2)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'round', source = '(def round 2)' WHERE display_name = 'side';
         UPDATE names SET name = 'bit-and', source = '(def bit-and 3)' WHERE kind = 'term' AND name = 'other';
         UPDATE members SET display_name = 'bit-and', source = '(def bit-and 3)' WHERE display_name = 'other';",
    );
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let ds: Vec<serde_json::Value> = err
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect();
    assert_eq!(ds.len(), 1, "{err}");
    assert_eq!(ds[0]["code"], "store.prelude_conflict", "{err}");
    let msg = ds[0]["message"].as_str().unwrap();
    assert!(
        msg.contains("define term `bit-and`, term `round`, which are now built-ins"),
        "{msg}"
    );
    let hint = ds[0]["hint"].as_str().unwrap();
    assert!(hint.contains("alang that wrote this image"), "{hint}");
    assert!(!new.exists(), "a failed migrate leaves no new image");
    assert_eq!(files(d), ["old.alang"], "no temporaries are left");
}

#[test]
fn migrate_names_a_single_builtin_clash_in_the_singular() {
    let tmp = temp("builtin");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "",
        "UPDATE names SET name = 'round', source = '(def round 2)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'round', source = '(def round 2)' WHERE display_name = 'side';",
    );
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("define term `round`, which is now a built-in"),
        "{err}"
    );
    assert_eq!(files(d), ["old.alang"]);
}

#[test]
fn a_namespaced_pow_migrates() {
    // Float power is `powf`, so `pow` is not a B1 name: `num.pow` (like std's `lib.std.int.pow`)
    // migrates.
    let tmp = temp("namespaced-pow");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "",
        "UPDATE names SET name = 'num.pow', source = '(def num.pow 2)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'num.pow', source = '(def num.pow 2)' WHERE display_name = 'side';",
    );
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let n = Codebase::open(&new).unwrap();
    assert!(
        names_of(&n, Kind::Term)
            .iter()
            .any(|(n, _, _)| n == "num.pow")
    );
}

#[test]
fn migrate_refuses_namespaced_names_that_end_in_a_builtin() {
    // `resolve::reserved`: a namespaced name may not end in a built-in name, so the import would
    // refuse each of these once B1's built-ins exist. Library names (std's) are left out. This
    // alang refuses them too, so they are defined under other names and renamed in SQL.
    let tmp = temp("namespaced-builtins");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(def geo.rnd (fn (x) (+ x 1)))\n\
         (effect fx.Logger (lgx : (-> String Unit)) (note : (-> Unit)))\n\
         (law geo.flr (fn (x) (eq x x)))\n\
         (data geo.Blob (Bites Int))",
        "UPDATE names SET name = 'geo.round' WHERE kind = 'term' AND name = 'geo.rnd';
         UPDATE names SET name = 'geo.floor' WHERE kind = 'law' AND name = 'geo.flr';",
    );
    // `Bytes` is a built-in type already, so no alang defines a constructor `geo.Bytes` today;
    // an older one could. Constructor and operation names are in their group's bytes.
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "data", "geo.Blob", b"Bites", b"Bytes");
    patch_group(&c, "effect", "fx.Logger", b"lgx", b"log");
    drop(c);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define constructor `geo.Bytes` of `geo.Blob` (ends in `Bytes`), \
             term `geo.round` (ends in `round`), \
             operation `fx.log` of `fx.Logger` (ends in `log`), \
             law `geo.floor` (ends in `floor`), which end in a built-in name"
        ),
        "{msg}"
    );
    assert!(!msg.contains("note"), "{msg}");
}

/// Replaces the one occurrence of `from` in the bytes of the group named `(kind, name)` with
/// `to`, and re-hashes it: every column holding the old hash then holds the new one. This makes
/// the image an older alang would have written for the patched source. `to` may differ in
/// length: a group's encoding has no byte-length prefix over a member or a type (lists count
/// their elements), so a splice that keeps the patched span well formed keeps the group
/// decodable. The re-hash is needed, not tidiness: loading a group checks its bytes against its
/// hash, so migrate's up-front check would otherwise fail with `internal` (a corrupt group).
fn patch_group(c: &rusqlite::Connection, kind: &str, name: &str, from: &[u8], to: &[u8]) {
    let (hash, bytes): (Vec<u8>, Vec<u8>) = c
        .query_row(
            "SELECT g.hash, g.bytes FROM groups g JOIN names n ON n.hash = g.hash \
             WHERE n.kind = ?1 AND n.name = ?2",
            rusqlite::params![kind, name],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .unwrap();
    let hits: Vec<usize> = (0..=bytes.len() - from.len())
        .filter(|&i| &bytes[i..i + from.len()] == from)
        .collect();
    assert_eq!(hits.len(), 1, "{name}: {hits:?}");
    let mut patched = bytes.clone();
    patched.splice(hits[0]..hits[0] + from.len(), to.iter().copied());
    c.execute(
        "UPDATE groups SET bytes = ?1 WHERE hash = ?2",
        rusqlite::params![patched, hash],
    )
    .unwrap();
    let new_hash = alang_store::Hash::of(&patched).0.to_vec();
    let tables: Vec<String> = c
        .prepare("SELECT name FROM sqlite_master WHERE type = 'table'")
        .unwrap()
        .query_map([], |r| r.get(0))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    for t in tables {
        let cols: Vec<String> = c
            .prepare(&format!("SELECT name FROM pragma_table_info('{t}')"))
            .unwrap()
            .query_map([], |r| r.get(0))
            .unwrap()
            .map(Result::unwrap)
            .collect();
        for col in cols {
            c.execute(
                &format!("UPDATE \"{t}\" SET \"{col}\" = ?1 WHERE \"{col}\" = ?2"),
                rusqlite::params![new_hash, hash],
            )
            .unwrap();
        }
    }
}

/// Migrates `old` into `dir/new.alang`, expecting the one up-front `store.prelude_conflict` and
/// nothing written; its message.
fn prelude_conflict(d: &Path, old: &Path) -> String {
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let ds: Vec<serde_json::Value> = err
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect();
    assert_eq!(ds.len(), 1, "{err}");
    assert_eq!(ds[0]["code"], "store.prelude_conflict", "{err}");
    let hint = ds[0]["hint"].as_str().unwrap();
    assert!(hint.contains("alang that wrote this image"), "{hint}");
    assert_eq!(files(d), ["old.alang"], "nothing is written");
    ds[0]["message"].as_str().unwrap().to_string()
}

#[test]
fn migrate_refuses_an_effect_operation_that_is_now_a_builtin() {
    // A top-level effect's operations are top-level names: `log` would be refused by the import
    // (`resolve.builtin_name`) once it is a built-in.
    let tmp = temp("builtin-op");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(effect Logger (lgx : (-> String Unit)) (note : (-> Unit)))",
        "",
    );
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "effect", "Logger", b"lgx", b"log");
    drop(c);
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains("define operation `log` of `Logger`, which is now a built-in"),
        "{msg}"
    );
    assert!(!msg.contains("note"), "{msg}");
}

#[test]
fn migrate_refuses_a_data_type_that_is_now_a_builtin_type() {
    // `Bytes` is a built-in type since B1. A data group's bytes don't contain its name, so
    // renaming in SQL gives the image an older alang would have made for `(data Bytes (B Int))`.
    let tmp = temp("builtin-type");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(data Blob (B Int))",
        "UPDATE names SET name = 'Bytes', source = '(data Bytes (B Int))' WHERE kind = 'data' AND name = 'Blob';
         UPDATE members SET display_name = 'Bytes', source = '(data Bytes (B Int))' WHERE display_name = 'Blob';
         UPDATE names SET name = 'round', source = '(def round 2)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'round', source = '(def round 2)' WHERE display_name = 'side';",
    );
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains("define type `Bytes`, term `round`, which are now built-ins"),
        "{msg}"
    );
}

#[test]
fn migrate_refuses_an_effect_named_like_a_builtin_type() {
    // A top-level `(effect Bytes ...)` would be refused by the import (`resolve.duplicate_type`).
    // An effect group's bytes don't contain its name, so renaming in SQL gives the image an older
    // alang would have made.
    let tmp = temp("builtin-effect");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(effect Blobfx (ping : (-> Unit)))",
        "UPDATE names SET name = 'Bytes', source = '(effect Bytes (ping : (-> Unit)))' \
           WHERE kind = 'effect' AND name = 'Blobfx';
         UPDATE members SET display_name = 'Bytes', source = '(effect Bytes (ping : (-> Unit)))' \
           WHERE display_name = 'Blobfx';",
    );
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains("define effect `Bytes`, which is now a built-in"),
        "{msg}"
    );
}

/// A current image with a third-party library `geo` installed at `mount` whose `rnd` is renamed
/// in SQL to `to` (a name ending in a built-in's, as an older alang would have installed from a
/// bundle with `(def round ...)`: a term group's bytes don't contain its name). Its `twice`
/// calls it, so the library's own code reaches it. Only `old.alang` is left in `d`.
fn geo_lib_image(d: &Path, mount: &str, to: &str) -> PathBuf {
    let dev = d.join("dev.alang");
    let src = d.join("geo.al");
    std::fs::write(
        &src,
        "(namespace geo)\n(def rnd (fn (x) (+ x 1)))\n(def twice (fn (x) (rnd (rnd x))))\n",
    )
    .unwrap();
    let ok = |out: Output| {
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        )
    };
    ok(alang(&[
        "define",
        "--codebase",
        dev.to_str().unwrap(),
        src.to_str().unwrap(),
    ]));
    let bundle = d.join("bundle");
    ok(alang(&[
        "lib",
        "pack",
        "--codebase",
        dev.to_str().unwrap(),
        "geo",
        bundle.to_str().unwrap(),
        "--version",
        "1.0.0",
    ]));
    let old = old_image_with(d, IMAGE_VERSION, "", "");
    ok(alang(&[
        "lib",
        "install",
        "--codebase",
        old.to_str().unwrap(),
        bundle.to_str().unwrap(),
        "--as",
        mount,
    ]));
    edit(
        &old,
        &format!(
            "UPDATE names SET name = '{mount}.{to}' WHERE kind = 'term' AND name = '{mount}.rnd';
             UPDATE names SET source = replace(source, 'rnd', '{to}') WHERE name LIKE '{mount}.%';
             UPDATE members SET display_name = replace(display_name, 'rnd', '{to}'), \
               source = replace(source, 'rnd', '{to}') WHERE display_name LIKE '{mount}.%';"
        ),
    );
    for f in [&dev, &src] {
        std::fs::remove_file(f).unwrap();
    }
    std::fs::remove_dir_all(&bundle).unwrap();
    old
}

#[test]
fn migrate_keeps_a_library_name_that_ends_in_a_builtin() {
    // A third-party library's `round`, from before `round` was built in. Its user can't rename
    // it, only upgrade or remove the library, so migrate keeps it, at `lib.geo` or any other
    // mount: names under a mount are exempt from the late-builtin check, and re-installing the
    // image's own bundle skips `resolve::reserved`. The library's `twice` still calls its own
    // `round`, not the built-in.
    for mount in ["lib.geo", "vendor.geo"] {
        let tmp = temp(&format!("builtin-lib-{mount}"));
        let d = tmp.path();
        let old = geo_lib_image(d, mount, "round");
        let new = d.join("new.alang");
        migrate_ok(&old, &new);
        let n = Codebase::open(&new).unwrap();
        assert!(
            n.current_member(Kind::Term, &format!("{mount}.round"))
                .unwrap()
                .is_some(),
            "{mount}.round is kept"
        );
        drop(n);
        let nb = new.to_str().unwrap();
        for (expr, want) in [
            (format!("({mount}.round 1)"), "2 : Int"),
            (format!("({mount}.twice 1)"), "3 : Int"),
        ] {
            let out = alang(&["eval", "--codebase", nb, &expr]);
            assert_eq!(
                String::from_utf8_lossy(&out.stdout).trim(),
                want,
                "{expr}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn migrate_refuses_an_unmounted_name_under_lib_that_ends_in_a_builtin() {
    // A name under `lib.` that no mount holds (as an older alang's `lib unmount --keep` left it)
    // is the user's: migrate refuses it up front, like any other user name.
    let tmp = temp("builtin-unmounted");
    let d = tmp.path();
    let old = geo_lib_image(d, "lib.geo", "within");
    edit(&old, "DELETE FROM libs WHERE mount = 'lib.geo';");
    let msg = prelude_conflict(d, &old);
    assert!(
        msg.contains(
            "define term `lib.geo.within` (ends in `within`), which ends in a built-in name"
        ),
        "{msg}"
    );
}

/// The embedded std's version, which `lib upgrade … lib.std builtin` reaches. Bump it with std.
const EMBEDDED_STD_VERSION: &str = "0.11.0";

#[test]
fn migrate_keeps_a_std_name_that_a_later_builtin_shadows() {
    // Std 0.8.0 (N5a) has `std.queue.internal.within`, and N7a made `within` a built-in. A
    // library's names are its author's, not the image owner's, so migrate keeps them (names under
    // a mount are exempt from the late-builtin check, and re-installing the image's own bundle
    // skips `resolve::reserved`); upgrading std then reaches the embedded one, which calls it
    // `balanced`.
    let tmp = temp("std-within");
    let d = tmp.path();
    let old = old_image_with(d, IMAGE_VERSION, "", "");
    // A term group's bytes don't contain its name: renaming in SQL (and in the sources that
    // mention it) is the std 0.8.0 an image from before N7a holds.
    edit(
        &old,
        &format!(
            "UPDATE names SET name = 'lib.std.queue.internal.within' \
           WHERE kind = 'term' AND name = 'lib.std.queue.internal.balanced';
         UPDATE names SET source = replace(source, 'internal.balanced', 'internal.within') \
           WHERE name LIKE 'lib.std.queue.%';
         UPDATE members SET \
           display_name = replace(display_name, 'internal.balanced', 'internal.within'), \
           source = replace(source, 'internal.balanced', 'internal.within') \
           WHERE display_name LIKE 'lib.std.queue.%';
         PRAGMA user_version = {};",
            PRE_N7A
        ),
    );
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let queue_names = |p: &Path| -> Vec<String> {
        let c = Codebase::open(p).unwrap();
        c.ls("lib.std.queue.internal")
            .unwrap()
            .into_iter()
            .filter(|i| i.kind == Kind::Term)
            .map(|i| i.name)
            .filter(|n| n.ends_with(".within") || n.ends_with(".balanced"))
            .collect()
    };
    assert_eq!(queue_names(&new), ["lib.std.queue.internal.within"]);
    assert!(todo_of(&new).is_empty(), "{:?}", todo_of(&new));
    let nb = new.to_str().unwrap();
    // push-back rebalances through queue's own internal.within, not the built-in.
    let size = "(lib.std.queue.queue-size (lib.std.queue.push-back 1 lib.std.queue.queue-empty))";
    let eval_size = || {
        let out = alang(&["eval", "--codebase", nb, size]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            "1 : Int",
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    eval_size();
    // Unmounting would make the kept name the user's, hiding the built-in: refused.
    let out = alang(&["lib", "unmount", "--codebase", nb, "lib.std", "--keep"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("resolve.reserved_name"), "{err}");
    assert!(err.contains("lib.std.queue.internal.within"), "{err}");
    assert!(
        err.contains("alang lib upgrade --codebase <file> lib.std builtin"),
        "{err}"
    );
    // Export refuses up front (importing the tree would refuse the name: installing std's bundle
    // reserves it), says to upgrade the library first, and writes nothing. So does packing it.
    let exported = d.join("exported");
    let out = alang(&["export", "--codebase", nb, exported.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("resolve.reserved_name"), "{err}");
    assert!(err.contains("lib.std.queue.internal.within"), "{err}");
    assert!(
        err.contains("alang lib upgrade --codebase <file> lib.std builtin")
            && err.contains("then export the image"),
        "{err}"
    );
    assert!(!exported.exists());
    let packed = d.join("packed");
    let out = alang(&[
        "lib",
        "pack",
        "--codebase",
        nb,
        "lib.std",
        packed.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("resolve.reserved_name"), "{err}");
    assert!(!packed.exists());
    let out = alang(&["lib", "upgrade", "--codebase", nb, "lib.std", "builtin"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(queue_names(&new), ["lib.std.queue.internal.balanced"]);
    let n = Codebase::open(&new).unwrap();
    assert_eq!(n.libs().unwrap()[0].version, EMBEDDED_STD_VERSION);
    drop(n);
    assert!(todo_of(&new).is_empty(), "{:?}", todo_of(&new));
    eval_size();
    // Upgraded, the image exports, and the tree imports into a fresh image.
    let out = alang(&["export", "--codebase", nb, exported.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let fresh = d.join("fresh.alang");
    let out = alang(&[
        "import",
        "--codebase",
        fresh.to_str().unwrap(),
        exported.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(queue_names(&fresh), ["lib.std.queue.internal.balanced"]);
    // User code still may not end a name in a built-in's: define refuses `geo.within` (and
    // migrate refuses it, `migrate_refuses_names_that_are_now_catch_builtins`).
    let src = d.join("geo.al");
    std::fs::write(&src, "(def geo.within 4)\n").unwrap();
    let out = alang(&["define", "--codebase", nb, src.to_str().unwrap()]);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("resolve.reserved_name"), "{err}");
    // Upgraded, std has no name a built-in shadows, so unmounting it (keeping its names) works.
    let out = alang(&["lib", "unmount", "--codebase", nb, "lib.std", "--keep"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(Codebase::open(&new).unwrap().libs().unwrap().is_empty());
}

/// A stand-in for std 0.4.0, the std of the format before L1's (format 5): its
/// version and a transparent `std.map.Map` with the constructors 0.5.0's opaque one keeps. It is
/// a packed bundle whose `lib.toml` records its state: if hashing changes, repack it (define its
/// sources in namespace `std` of a fresh image, then `alang lib pack --codebase IMG std DIR
/// --name std --version 0.4.0`).
const STD_0_4_0: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../alang-mcp/tests/fixtures/std-0.4.0"
);

/// User code over std.map (shared with alang-mcp's std tests): `size` matches `MapNode` and
/// `blank` builds `MapLeaf` outside `std.map`; `count` uses only std.map's functions.
const MAP_USERS: &str = include_str!("../../alang-mcp/tests/fixtures/std-0.4.0-users.al");

/// An image at `dir/old.alang` as the alang before L1 (format 5) left it: std 0.4.0
/// (`STD_0_4_0`), installed as the builtin, and `MAP_USERS`, without the tls prelude group (N6).
fn pre_l1_image(dir: &Path) -> PathBuf {
    let p = dir.join("old.alang");
    let b = alang_mcp::tree::read_bundle(Path::new(STD_0_4_0)).unwrap();
    assert_eq!(b.manifest.version, "0.4.0");
    let mut c = Codebase::open(&p).unwrap();
    c.install(&b, None, "builtin").unwrap();
    c.define(MAP_USERS).unwrap();
    drop(c);
    let c = rusqlite::Connection::open(&p).unwrap();
    c.execute_batch("PRAGMA user_version = 5;").unwrap();
    strip_prelude_group(&c, alang_store::tls_prelude_hash(), "TlsError");
    p
}

/// The todo rows of the image at `p`, as (name, reason).
fn todo_of(p: &Path) -> Vec<(String, String)> {
    Codebase::open(p)
        .unwrap()
        .todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.name, t.reason))
        .collect()
}

#[test]
fn a_pre_l1_image_migrates_and_its_std_upgrade_applies_the_opaque_rule() {
    let tmp = temp("pre-l1");
    let d = tmp.path();
    let old = pre_l1_image(d);
    let db = old.to_str().unwrap();
    // Opening it says to migrate.
    let out = alang(&["eval", "--codebase", db, "1"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("store.needs_migration"), "{err}");
    let want = format!("format 5, now {IMAGE_VERSION}");
    assert!(err.contains(&want), "{err}");
    assert!(err.contains("alang migrate OLD NEW"), "{err}");

    // Migrated, it keeps its std copy: 0.4.0's Map is not opaque, so nothing is in todo yet.
    let new = d.join("new.alang");
    let stdout = migrate_ok(&old, &new);
    assert!(
        stdout.contains("migrated 3 names (1 libraries)"),
        "{stdout}"
    );
    let n = Codebase::open(&new).unwrap();
    let libs = n.libs().unwrap();
    assert_eq!(
        (libs[0].mount.as_str(), libs[0].version.as_str()),
        ("lib.std", "0.4.0")
    );
    drop(n);
    assert!(todo_of(&new).is_empty(), "{:?}", todo_of(&new));
    let nb = new.to_str().unwrap();
    let out = alang(&["eval", "--codebase", nb, "(size blank)"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "0 : Int");

    // Upgrading to the builtin std makes Map opaque (since 0.5.0): the code that takes it apart
    // or builds it outside std.map goes to todo with the opaque rule; `count` moves.
    let upgrade = |dry: bool| {
        let mut args = vec!["lib", "upgrade", "--codebase", nb, "lib.std", "builtin"];
        if dry {
            args.push("--dry-run");
        }
        let out = alang(&args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let dry = upgrade(true);
    assert_eq!(
        Codebase::open(&new).unwrap().libs().unwrap()[0].version,
        "0.4.0"
    );
    assert!(todo_of(&new).is_empty(), "a dry run changes nothing");
    let u = upgrade(false);
    assert_eq!(u, dry);
    let names = |v: &serde_json::Value| -> Vec<String> {
        v.as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap().to_string())
            .collect()
    };
    let mut todo = names(&u["todo"]);
    todo.sort();
    assert_eq!(todo, ["blank", "size"], "{u:#}");
    assert!(names(&u["moved"]).contains(&"count".to_string()), "{u:#}");
    let n = Codebase::open(&new).unwrap();
    assert_eq!(n.libs().unwrap()[0].version, EMBEDDED_STD_VERSION);
    drop(n);
    let rows = todo_of(&new);
    assert_eq!(rows.len(), 2, "{rows:?}");
    for (name, reason) in &rows {
        assert!(
            reason.starts_with("lib.upgraded: resolve.opaque_ctor:")
                && reason.contains("lib.std.map.Map"),
            "{name}: {reason}"
        );
    }
}

/// An effect row's encoding (tag 3: builtin labels only) with `labels`, before its tail.
fn row_bytes(labels: &[&str]) -> Vec<u8> {
    let mut out = vec![3];
    out.extend_from_slice(&(labels.len() as u32).to_le_bytes());
    for l in labels {
        out.extend_from_slice(&(l.len() as u32).to_le_bytes());
        out.extend_from_slice(l.as_bytes());
    }
    out
}

/// The current member of `(kind, name)` in the image at `p`, as raw SQL sees it.
fn hash_in(p: &Path, kind: &str, name: &str) -> Vec<u8> {
    rusqlite::Connection::open(p)
        .unwrap()
        .query_row(
            "SELECT hash FROM names WHERE kind = ?1 AND name = ?2",
            [kind, name],
            |r| r.get(0),
        )
        .unwrap()
}

#[test]
fn migrate_repoints_fresh_locks_and_notes_whose_hashes_change() {
    // L1 (Task 12b): a heap read at a type variable has `div`, since the variable may become a
    // canonical-via type that holds a function. Format 5 stored `get`'s scheme without it, so
    // its hash changes when migrate re-infers it, and so does the hash of the law that mentions
    // it. The old image is made by patching `div` out of the stored scheme. Format 6 (before N6)
    // runs the same case: N6 changed no inference, but its format bump must re-point a fresh lock
    // and note just the same when a hash does change (any future inference change would).
    for format in [5, 6] {
        repoints_fresh_locks_and_notes_from(format);
    }
}

/// `migrate_repoints_fresh_locks_and_notes_whose_hashes_change` for an image of `format`,
/// without std (re-added by migrate) or the tls prelude group, as an image before N6 has.
fn repoints_fresh_locks_and_notes_from(format: i64) {
    let tmp = temp(&format!("rehash-v{format}"));
    let d = tmp.path();
    let old = d.join("old.alang");
    let db = old.to_str().unwrap();
    let src = d.join("get.al");
    std::fs::write(
        &src,
        "(def get (fn (r x) (let ((v (ref-get r))) (if (eq v x) v x))))\n\
         (law get-there (fn (x) (let ((g get)) (eq (+ x 0) x))))\n",
    )
    .unwrap();
    let note = d.join("note.txt");
    std::fs::write(&note, "Reads the cell.\n").unwrap();
    for args in [
        ["define", "--codebase", db, src.to_str().unwrap()].as_slice(),
        &["lib", "remove", "--codebase", db, "lib.std"],
        &["lock", "--codebase", db, "get-there"],
        &[
            "note",
            "add",
            "--codebase",
            db,
            "get",
            note.to_str().unwrap(),
        ],
    ] {
        let out = alang(args);
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for f in [&src, &note] {
        std::fs::remove_file(f).unwrap();
    }
    let get_now = hash_in(&old, "term", "get");
    {
        let c = rusqlite::Connection::open(&old).unwrap();
        patch_group(
            &c,
            "term",
            "get",
            &row_bytes(&["st", "div"]),
            &row_bytes(&["st"]),
        );
        let get_old = hash_in(&old, "term", "get");
        // The law's bytes name get by hash.
        patch_group(&c, "law", "get-there", &get_now, &get_old);
        c.execute_batch(&format!("PRAGMA user_version = {format};"))
            .unwrap();
        strip_prelude_group(&c, alang_store::tls_prelude_hash(), "TlsError");
    }
    let o = Codebase::open_legacy(&old).unwrap();
    let ty = |c: &Codebase| {
        c.ls("get")
            .unwrap()
            .into_iter()
            .find(|i| i.name == "get")
            .unwrap()
            .type_text
    };
    assert_eq!(ty(&o), "(forall (a) (-> (Ref a) a (! [st] a)))");
    let (ol, on) = (o.locks().unwrap(), o.notes("get").unwrap());
    assert_eq!(ol[0].state, LockState::Locked, "{ol:?}");
    assert!(!on[0].stale, "{on:?}");
    drop(o);

    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let n = Codebase::open(&new).unwrap();
    assert_eq!(ty(&n), "(forall (a) (-> (Ref a) a (! [st div] a)))");
    let get = n.current_member(Kind::Term, "get").unwrap().unwrap();
    let law = n.current_member(Kind::Law, "get-there").unwrap().unwrap();
    assert_ne!(
        get.hash.0.to_vec(),
        hash_in(&old, "term", "get"),
        "get moved"
    );
    // The lock was fresh: it is re-locked at the law's new member, with its date and source.
    let nl = n.locks().unwrap();
    assert_eq!(nl.len(), 1, "{nl:?}");
    assert_ne!(nl[0].at, ol[0].at, "the law's hash changed");
    assert_eq!(nl[0].at, law);
    assert_eq!(nl[0].state, LockState::Locked);
    assert_eq!(
        (&nl[0].locked_at, &nl[0].source),
        (&ol[0].locked_at, &ol[0].source)
    );
    // The note was fresh: it follows get to its new member.
    let nn = n.notes("get").unwrap();
    assert_eq!(nn.len(), 1);
    assert!(!nn[0].stale, "{nn:?}");
    assert_eq!((nn[0].id, &nn[0].text), (on[0].id, &on[0].text));
    assert!(n.todo().unwrap().is_empty(), "{:?}", n.todo().unwrap());
}

// Y1: `do`, `cond`, `else` and `->>` are keywords since `KEYWORDS_SINCE`. An older image's
// sources may use them where they can't be written back; migrate scans those (libraries'
// included) and refuses them up front. Group bytes don't hold binder names or a definition's
// name, so renaming in SQL gives the image an older alang would have made for such sources. A
// namespaced name ending in a keyword (`geo.do`) prints in full where its short name would be the
// keyword, so it migrates.

/// SQL that sets the stored source of the current `kind` `name` to `src`.
fn set_source(kind: &str, name: &str, src: &str) -> String {
    format!(
        "UPDATE names SET source = '{src}' WHERE kind = '{kind}' AND name = '{name}';\n\
         UPDATE members SET source = '{src}' WHERE display_name = '{name}';\n"
    )
}

/// The `parse.reserved_word` diagnostic of a refused migrate of `old` into `dir/new.alang`,
/// checking that nothing is written: (message, hint).
fn keyword_refusal(d: &Path, old: &Path) -> (String, String) {
    let before = std::fs::read(old).unwrap();
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let ds: Vec<serde_json::Value> = err
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect();
    assert_eq!(ds.len(), 1, "{err}");
    assert_eq!(ds[0]["code"], "parse.reserved_word", "{err}");
    assert!(!new.exists(), "a refused migrate writes nothing");
    assert_eq!(files(d), ["old.alang"], "no temporaries are left");
    assert_eq!(std::fs::read(old).unwrap(), before, "OLD is untouched");
    let field = |k: &str| ds[0][k].as_str().unwrap().to_string();
    (field("message"), field("hint"))
}

#[test]
fn migrate_lists_every_source_that_uses_a_new_keyword() {
    // One row per place a whole symbol can be a keyword: a top-level name and its caller, a
    // parameter, a let name, a pattern variable, a handler's resume binder, a type variable (in
    // a term's and a type's source), an operation of a top-level effect, a law's name, and
    // several in one.
    let tmp = temp("y1-keywords");
    let d = tmp.path();
    let sql = [
        "UPDATE names SET name = 'cond', source = '(def cond (fn (x) x))' \
           WHERE kind = 'term' AND name = 'lonely';
         UPDATE members SET display_name = 'cond', source = '(def cond (fn (x) x))' \
           WHERE display_name = 'lonely';\n"
            .to_string(),
        set_source("term", "calls", "(def calls (fn (x) (cond x)))"),
        set_source("term", "walk", "(def walk (fn (do) do))"),
        set_source("term", "lets", "(def lets (fn (x) (let ((else x)) else)))"),
        set_source(
            "term",
            "pat",
            "(def pat (fn (s) (match s ((Circle ->>) ->>) ((Square w) w))))",
        ),
        set_source(
            "term",
            "hnd",
            "(def hnd (fn () (handle (askx) (askx (do) (do 1)))))",
        ),
        set_source(
            "term",
            "tv",
            "(def tv : (forall (cond) (-> cond cond)) (fn (x) x))",
        ),
        set_source("term", "pick", "(def pick (fn (else ->>) (->> else)))"),
        set_source("data", "Boxy", "(data (Boxy do) (Boxed do))"),
        set_source("effect", "Askx", "(effect Askx (do : (-> Int)))"),
        "UPDATE names SET name = 'cond', source = '(law cond (fn (x) (eq x x)))' \
           WHERE kind = 'law' AND name = 'lawful';
         UPDATE members SET display_name = 'cond', source = '(law cond (fn (x) (eq x x)))' \
           WHERE display_name = 'lawful';\n"
            .to_string(),
    ]
    .concat();
    let old = old_image_with(
        d,
        alang_store::KEYWORDS_SINCE - 1,
        "(def lonely (fn (x) x))\n(def calls (fn (x) (lonely x)))\n(def walk (fn (x) x))\n\
         (def lets (fn (x) x))\n(def pat (fn (s) s))\n(def tv (fn (x) x))\n\
         (def pick (fn (x y) (x y)))\n(data (Boxy a) (Boxed a))\n\
         (effect Askx (askx : (-> Int)))\n(def hnd (fn () (handle (askx) (askx (k) (k 1)))))\n\
         (law lawful (fn (x) (eq x x)))",
        &sql,
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.contains(
            "this codebase's sources use words that are now keywords or typed holes: type `Boxy` (uses `do`), \
             term `calls` (uses `cond`), term `cond` (uses `cond`), term `hnd` (uses `do`), \
             term `lets` (uses `else`), term `pat` (uses `->>`), \
             term `pick` (uses `else`, `->>`), term `tv` (uses `cond`), term `walk` (uses `do`), \
             law `cond` (uses `cond`), effect `Askx` (uses `do`)"
        ),
        "{msg}"
    );
    assert_eq!(hint, alang_store::OLDER_ALANG_HINT, "only user names");
    assert!(hint.contains("older alang"), "{hint}");
}

#[test]
fn names_that_end_in_a_new_keyword_migrate() {
    // `geo.do`, `geo.handle` and an operation `fx.do` are written in full where their short
    // names would be keywords, so a pre-Y1 image holding them and their users migrates.
    let tmp = temp("y1-tails");
    let d = tmp.path();
    let old = old_image_with(
        d,
        alang_store::KEYWORDS_SINCE - 1,
        "(def geo.do 1)\n(def geo.handle 2)\n\
         (def geo.user (fn (x) (+ x (+ geo.do geo.handle))))\n\
         (effect fx.E (fx.do : (-> Int)))\n(def fx.go (fn () (fx.do)))\n\
         (def fx.run (fn () (handle (fx.go) (fx.do (k) (k 1)))))",
        "",
    );
    let before = {
        let c = Codebase::open_legacy(&old).unwrap();
        Kind::ALL.map(|k| names_of(&c, k))
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    for (k, b) in Kind::ALL.iter().zip(&before) {
        let after: Vec<_> = names_of(&c, *k)
            .into_iter()
            .filter(|(n, _, _)| !n.starts_with("lib."))
            .collect();
        let b: Vec<_> = b
            .iter()
            .filter(|(n, _, _)| !n.starts_with("lib."))
            .cloned()
            .collect();
        assert_eq!(after, b, "{k:?} names and hashes survive");
    }
    assert_eq!(
        c.view("geo.user").unwrap().source,
        "(namespace geo)\n(def user (fn (x) (+ x (+ geo.do geo.handle))))"
    );
    assert_eq!(c.view("geo.do").unwrap().source, "(def geo.do 1)");
    drop(c);
    let out = alang(&[
        "eval",
        "--codebase",
        new.to_str().unwrap(),
        "(+ (geo.user 1) (fx.run))",
    ]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "5 : Int",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn migrate_keeps_hashes_and_prints_discarding_lets_as_do() {
    // A pre-Y1 alang stored a discarding let as written; this one prints it as `(do …)`, with the
    // same core and so the same hash.
    let tmp = temp("y1-clean");
    let d = tmp.path();
    let let_src = "(def w (fn () (let ((_ (println \"a\"))) 1)))";
    let old = old_image_with(
        d,
        alang_store::KEYWORDS_SINCE - 1,
        let_src,
        &set_source("term", "w", let_src),
    );
    let before = {
        let c = Codebase::open_legacy(&old).unwrap();
        c.view("w").unwrap().item.hash
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    let v = c.view("w").unwrap();
    assert_eq!(v.item.hash, before);
    assert_eq!(v.source, "(def w (fn () (do (println \"a\") 1)))");
}

#[test]
fn an_image_in_the_y1_format_is_not_scanned() {
    // Its printed sources use `do` legitimately; migrating a current image must not refuse it.
    let tmp = temp("y1-current");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        "(def w (fn () (do (println \"a\") 1)))",
        "",
    );
    let stored: String = rusqlite::Connection::open(&old)
        .unwrap()
        .query_row(
            "SELECT source FROM names WHERE kind = 'term' AND name = 'w'",
            [],
            |r| r.get(0),
        )
        .unwrap();
    assert!(stored.contains("(do "), "{stored}");
    migrate_ok(&old, &d.join("new.alang"));
}

// LR1: `letrec` is a keyword since `LETREC_SINCE`. An image is scanned only for the words
// reserved since its format: a format-(`LETREC_SINCE` - 1) image for `letrec` alone (its
// printed sources use `do` legitimately), an older one for Y1's words too.

#[test]
fn migrate_lists_every_source_that_uses_letrec_as_a_name() {
    let tmp = temp("lr1-letrec");
    let d = tmp.path();
    let do_src = "(def w (fn () (do (println \"a\") 1)))";
    let sql = [
        rename_sql("term", "side", "letrec", "(def letrec 2)"),
        set_source("term", "walk", "(def walk (fn (letrec) letrec))"),
        set_source("term", "w", do_src),
    ]
    .concat();
    let old = old_image_with(
        d,
        alang_store::LETREC_SINCE - 1,
        &format!("(def walk (fn (x) x))\n{do_src}"),
        &sql,
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.contains(
            "this codebase's sources use words that are now keywords or typed holes: term `letrec` \
             (uses `letrec`), term `walk` (uses `letrec`)"
        ),
        "{msg}"
    );
    assert!(!msg.contains("term `w`"), "`do` is not scanned: {msg}");
    assert_eq!(hint, alang_store::OLDER_ALANG_HINT, "only user names");
}

#[test]
fn an_image_from_before_y1_is_scanned_for_letrec_too() {
    let tmp = temp("lr1-y1-letrec");
    let d = tmp.path();
    let sql = [
        set_source("term", "walk", "(def walk (fn (do letrec) (letrec do)))"),
        set_source(
            "term",
            "lets",
            "(def lets (fn (x) (let ((letrec x)) letrec)))",
        ),
    ]
    .concat();
    let old = old_image_with(
        d,
        alang_store::KEYWORDS_SINCE - 1,
        "(def walk (fn (x y) (x y)))\n(def lets (fn (x) x))",
        &sql,
    );
    let (msg, _) = keyword_refusal(d, &old);
    assert!(
        msg.contains(
            "this codebase's sources use words that are now keywords or typed holes: term `lets` \
             (uses `letrec`), term `walk` (uses `do`, `letrec`)"
        ),
        "{msg}"
    );
}

#[test]
fn a_name_ending_in_letrec_migrates() {
    // `geo.letrec` (no internal names) prints in full, so a format-(`LETREC_SINCE` - 1) image
    // holding it and a user of it migrates with their hashes.
    let tmp = temp("lr1-tail");
    let d = tmp.path();
    let old = old_image_with(
        d,
        alang_store::LETREC_SINCE - 1,
        "(def geo.letrec 2)\n(def geo.user (fn (x) (+ x geo.letrec)))",
        "",
    );
    let before = {
        let c = Codebase::open_legacy(&old).unwrap();
        ["geo.letrec", "geo.user"].map(|n| c.view(n).unwrap().item.hash)
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    assert_eq!(
        ["geo.letrec", "geo.user"].map(|n| c.view(n).unwrap().item.hash),
        before
    );
    assert_eq!(c.view("geo.letrec").unwrap().source, "(def geo.letrec 2)");
    assert_eq!(
        c.view("geo.user").unwrap().source,
        "(namespace geo)\n(def user (fn (x) (+ x geo.letrec)))"
    );
    drop(c);
    let out = alang(&["eval", "--codebase", new.to_str().unwrap(), "(geo.user 1)"]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "3 : Int",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn an_image_from_before_lr1_using_do_migrates() {
    // `do` was a keyword already in its format, so its printed `(do …)` is not scanned.
    let tmp = temp("lr1-do");
    let d = tmp.path();
    let src = "(def w (fn () (do (println \"a\") 1)))";
    let old = old_image_with(
        d,
        alang_store::LETREC_SINCE - 1,
        src,
        &set_source("term", "w", src),
    );
    let before = {
        let c = Codebase::open_legacy(&old).unwrap();
        c.view("w").unwrap().item.hash
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    let v = c.view("w").unwrap();
    assert_eq!(v.item.hash, before);
    assert_eq!(v.source, src);
}

// TH1: a symbol starting with `?` is a typed hole since `HOLES_SINCE`. An older image's source
// using one would re-read as a hole, so migrate refuses it.
#[test]
fn migrate_refuses_sources_that_use_a_question_mark_name() {
    let tmp = temp("th1-holes");
    let d = tmp.path();
    let sql = [
        rename_sql("term", "side", "?side", "(def ?side 2)"),
        set_source("term", "walk", "(def walk (fn (x) (+ x ?side)))"),
    ]
    .concat();
    let old = old_image_with(
        d,
        alang_store::HOLES_SINCE - 1,
        "(def walk (fn (x) (+ x side)))\n(def sorted? (fn (x) true))",
        &sql,
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.contains(
            "term `?side` (uses `?side`, which is now a typed hole), \
             term `walk` (uses `?side`, which is now a typed hole)"
        ),
        "{msg}"
    );
    assert!(!msg.contains("sorted?"), "{msg}");
    assert_eq!(hint, alang_store::OLDER_ALANG_HINT, "only user names");
}

#[test]
fn migrate_refuses_a_library_name_with_a_question_mark_segment() {
    // `lib.geo.?r` is `(def ?r …)` in its bundle; its caller `side` is listed once, for the
    // symbol it writes.
    let tmp = temp("th1-lib-name");
    let d = tmp.path();
    let old = geo_lib_image(d, "lib.geo", "?r");
    edit(
        &old,
        &format!(
            "{}PRAGMA user_version = {};",
            set_source("term", "side", "(def side (lib.geo.?r 1))"),
            alang_store::HOLES_SINCE - 1
        ),
    );
    let (msg, _) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: \
             term `lib.geo.?r` (uses `lib.geo.?r`, which is now a typed hole) in library `lib.geo`, \
             term `lib.geo.twice` (uses `lib.geo.?r`, which is now a typed hole) in library \
             `lib.geo`, term `side` (uses `lib.geo.?r`, which is now a typed hole)"
        ),
        "{msg}"
    );
}

#[test]
fn a_current_image_using_the_letrec_form_migrates_with_the_same_hash() {
    let tmp = temp("lr1-current");
    let d = tmp.path();
    let src = "(def f (fn (n) (letrec ((g (fn (k) k))) (g n))))";
    let old = old_image_with(d, IMAGE_VERSION, src, "");
    let before = Codebase::open(&old).unwrap().view("f").unwrap().item.hash;
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    let v = c.view("f").unwrap();
    assert_eq!(v.item.hash, before);
    assert_eq!(v.source, src);
}

#[test]
fn migrate_refuses_a_library_source_that_uses_a_new_keyword() {
    // A library's sources are scanned too: re-installing a bundle that binds `do` would fail at
    // import, and one that calls `(do x)` would re-parse as sequencing. Its user can't rename it,
    // only upgrade or remove the library. Here `lib.geo.rnd`'s parameter is `do` (its source has
    // no other `x`), as an older alang could have installed.
    let tmp = temp("y1-lib");
    let d = tmp.path();
    let old = geo_lib_image(d, "lib.geo", "rnd");
    edit(
        &old,
        &format!(
            "UPDATE names SET source = replace(source, 'x', 'do') WHERE name = 'lib.geo.rnd';
             UPDATE members SET source = replace(source, 'x', 'do') \
               WHERE display_name = 'lib.geo.rnd';
             PRAGMA user_version = {};",
            alang_store::KEYWORDS_SINCE - 1
        ),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: term `lib.geo.rnd` (uses `do`) in library `lib.geo`"
        ),
        "{msg}"
    );
    // std is installed in this image too, and none of its sources use the words.
    assert!(!msg.contains("lib.std"), "{msg}");
    assert_eq!(
        hint,
        "upgrade or remove library `lib.geo` with the alang that wrote this image, then migrate \
         again"
    );
}

#[test]
fn migrate_refuses_a_library_name_that_is_a_new_keyword_in_its_bundle() {
    // A bundle's names are relative to its mount: `lib.geo.do` is `(def do …)` there, and its
    // `twice` calls `(do (do x))`, which can't be written back. So both are refused.
    let tmp = temp("y1-lib-name");
    let d = tmp.path();
    let old = geo_lib_image(d, "lib.geo", "do");
    // A user name calling it is listed too: upgrading or removing the library breaks it.
    edit(
        &old,
        &format!(
            "{}PRAGMA user_version = {};",
            set_source("term", "side", "(def side (lib.geo.do 1))"),
            alang_store::KEYWORDS_SINCE - 1
        ),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: term `lib.geo.do` (uses `do`) in library `lib.geo`, \
             term `lib.geo.twice` (uses `do`) in library `lib.geo`, \
             term `side` (uses `lib.geo.do`)"
        ),
        "{msg}"
    );
    assert_eq!(
        hint,
        format!(
            "upgrade or remove library `lib.geo` with the alang that wrote this image; {}",
            alang_store::OLDER_ALANG_HINT
        )
    );
}

#[test]
fn a_library_name_that_ends_in_a_new_keyword_migrates() {
    // `lib.geo.sub.do` is `sub.do` in its bundle, which is written in full, so the library
    // migrates and its `twice` still calls its own `sub.do`.
    let tmp = temp("y1-lib-tail");
    let d = tmp.path();
    let old = geo_lib_image(d, "lib.geo", "sub.do");
    edit(
        &old,
        &format!("PRAGMA user_version = {};", alang_store::KEYWORDS_SINCE - 1),
    );
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let out = alang(&[
        "eval",
        "--codebase",
        new.to_str().unwrap(),
        "(lib.geo.twice 1)",
    ]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "3 : Int",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn a_refusal_names_every_library_and_keeps_the_user_hint() {
    // Two libraries (the same bundle at two mounts) and a user name use the keywords: the hint
    // says to upgrade or remove both libraries and to rename the user's, and ends with "then
    // migrate again".
    let tmp = temp("y1-libs");
    let d = tmp.path();
    let dev = d.join("dev.alang");
    let src = d.join("geo.al");
    std::fs::write(&src, "(namespace geo)\n(def rnd (fn (x) (+ x 1)))\n").unwrap();
    let ok = |out: Output| {
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        )
    };
    ok(alang(&[
        "define",
        "--codebase",
        dev.to_str().unwrap(),
        src.to_str().unwrap(),
    ]));
    let bundle = d.join("bundle");
    ok(alang(&[
        "lib",
        "pack",
        "--codebase",
        dev.to_str().unwrap(),
        "geo",
        bundle.to_str().unwrap(),
        "--version",
        "1.0.0",
    ]));
    let old = old_image_with(d, IMAGE_VERSION, "(def walk (fn (x) x))", "");
    for mount in ["vendor.geo", "lib.geo"] {
        ok(alang(&[
            "lib",
            "install",
            "--codebase",
            old.to_str().unwrap(),
            bundle.to_str().unwrap(),
            "--as",
            mount,
        ]));
    }
    for f in [&dev, &src] {
        std::fs::remove_file(f).unwrap();
    }
    std::fs::remove_dir_all(&bundle).unwrap();
    edit(
        &old,
        &[
            set_source("term", "walk", "(def walk (fn (do) do))"),
            set_source("term", "lib.geo.rnd", "(def lib.geo.rnd (fn (else) else))"),
            set_source(
                "term",
                "vendor.geo.rnd",
                "(def vendor.geo.rnd (fn (cond) cond))",
            ),
            format!("PRAGMA user_version = {};", alang_store::KEYWORDS_SINCE - 1),
        ]
        .concat(),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: term `lib.geo.rnd` (uses `else`) in library `lib.geo`, \
             term `vendor.geo.rnd` (uses `cond`) in library `vendor.geo`, \
             term `walk` (uses `do`)"
        ),
        "{msg}"
    );
    assert_eq!(
        hint,
        format!(
            "upgrade or remove libraries `lib.geo`, `vendor.geo` with the alang that wrote this \
             image; {}",
            alang_store::OLDER_ALANG_HINT
        )
    );
}

#[test]
fn a_name_ending_in_a_new_keyword_that_uses_internals_is_refused() {
    // `geo.do` is printed at the root, which can't use `geo.internal.helper`: the import would
    // fail late with `resolve.private`, so migrate refuses it up front.
    let tmp = temp("y1-internal");
    let d = tmp.path();
    // Defined under its namespace (a root batch can't use `geo.internal.helper`), then renamed.
    let old = old_image_with(d, IMAGE_VERSION, "", "");
    let src = d.join("geo.al");
    std::fs::write(
        &src,
        "(namespace geo)\n(def internal.helper (fn (x) (+ x 1)))\n\
         (def dx (fn (x) (internal.helper x)))\n",
    )
    .unwrap();
    let out = alang(&[
        "define",
        "--codebase",
        old.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::remove_file(&src).unwrap();
    edit(
        &old,
        &format!(
            "UPDATE names SET name = 'geo.do', source = replace(source, 'geo.dx', 'geo.do') \
               WHERE kind = 'term' AND name = 'geo.dx';
             UPDATE members SET display_name = 'geo.do', \
               source = replace(source, 'geo.dx', 'geo.do') WHERE display_name = 'geo.dx';
             PRAGMA user_version = {};",
            alang_store::KEYWORDS_SINCE - 1
        ),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: term `geo.do` (ends in `do` and uses internal names)"
        ),
        "{msg}"
    );
    assert_eq!(hint, alang_store::OLDER_ALANG_HINT);
}

#[test]
fn a_library_name_ending_in_a_new_keyword_that_uses_internals_is_refused() {
    // In its bundle `lib.geo.sub.do` is `sub.do`, printed at the bundle's root, which can't use
    // `sub.internal.helper`: re-packing it would fail with `lib.unprintable`.
    let tmp = temp("y1-lib-internal");
    let d = tmp.path();
    let dev = d.join("dev.alang");
    let ok = |out: Output| {
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        )
    };
    for (file, text) in [
        (
            "sub.al",
            "(namespace geo.sub)\n(def internal.helper (fn (x) (+ x 1)))\n\
             (def dx (fn (x) (internal.helper x)))\n",
        ),
        (
            "geo.al",
            "(namespace geo)\n(def twice (fn (x) (sub.dx (sub.dx x))))\n",
        ),
    ] {
        let src = d.join(file);
        std::fs::write(&src, text).unwrap();
        ok(alang(&[
            "define",
            "--codebase",
            dev.to_str().unwrap(),
            src.to_str().unwrap(),
        ]));
        std::fs::remove_file(&src).unwrap();
    }
    let bundle = d.join("bundle");
    ok(alang(&[
        "lib",
        "pack",
        "--codebase",
        dev.to_str().unwrap(),
        "geo",
        bundle.to_str().unwrap(),
        "--version",
        "1.0.0",
    ]));
    let old = old_image_with(d, IMAGE_VERSION, "", "");
    ok(alang(&[
        "lib",
        "install",
        "--codebase",
        old.to_str().unwrap(),
        bundle.to_str().unwrap(),
    ]));
    std::fs::remove_file(&dev).unwrap();
    std::fs::remove_dir_all(&bundle).unwrap();
    edit(
        &old,
        &format!(
            "UPDATE names SET name = 'lib.geo.sub.do' \
               WHERE kind = 'term' AND name = 'lib.geo.sub.dx';
             UPDATE names SET source = replace(source, 'sub.dx', 'sub.do') \
               WHERE name LIKE 'lib.geo.%';
             UPDATE members SET display_name = replace(display_name, 'sub.dx', 'sub.do'), \
               source = replace(source, 'sub.dx', 'sub.do') WHERE display_name LIKE 'lib.geo.%';
             PRAGMA user_version = {};",
            alang_store::KEYWORDS_SINCE - 1
        ),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: term `lib.geo.sub.do` (ends in `do` and uses internal names) \
             in library `lib.geo`"
        ),
        "{msg}"
    );
    assert_eq!(
        hint,
        "upgrade or remove library `lib.geo` with the alang that wrote this image, then migrate \
         again"
    );
}

#[test]
fn a_spec_or_an_effect_printed_at_the_root_that_uses_internals_is_refused() {
    // A spec of `geo.do` is printed under its target, at the root, so its property can't use
    // `geo.internal.helper`; an effect whose operation is `geo.do` is printed at the root too, so
    // its operation can't take a `geo.internal.T`. Both are defined in their namespace and
    // renamed in SQL, as an image from before Y1 would hold them.
    let tmp = temp("y1-spec-effect");
    let d = tmp.path();
    let old = old_image_with(d, IMAGE_VERSION, "", "");
    let src = d.join("geo.al");
    std::fs::write(
        &src,
        "(namespace geo)\n(def internal.helper (fn (x) (+ x 1)))\n(def dx (fn (x) (+ x 1)))\n\
         (spec dx : (-> Int Int) (prop p (fn (x) (eq (dx x) (internal.helper x)))))\n\
         (data internal.T (internal.MkT Int))\n(effect E (dy : (-> internal.T)))\n",
    )
    .unwrap();
    let out = alang(&[
        "define",
        "--codebase",
        old.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::remove_file(&src).unwrap();
    edit(
        &old,
        &format!(
            "UPDATE names SET name = replace(name, 'geo.dx', 'geo.do'), \
               source = replace(source, 'geo.dx', 'geo.do') WHERE name LIKE 'geo.dx%';
             UPDATE members SET display_name = replace(display_name, 'geo.dx', 'geo.do'), \
               source = replace(source, 'geo.dx', 'geo.do') WHERE display_name LIKE 'geo.dx%';
             UPDATE names SET source = replace(source, 'geo.dy', 'geo.do') \
               WHERE kind = 'effect' AND name = 'geo.E';
             PRAGMA user_version = {};",
            alang_store::KEYWORDS_SINCE - 1
        ),
    );
    let (msg, hint) = keyword_refusal(d, &old);
    assert!(
        msg.ends_with(
            "now keywords or typed holes: spec `geo.do/p` (ends in `do` and uses internal names), \
             effect `geo.E` (has the operation `geo.do` and uses internal names)"
        ),
        "{msg}"
    );
    assert_eq!(hint, alang_store::OLDER_ALANG_HINT);
}

#[test]
fn migrate_points_an_unprintable_name_at_the_alang_that_made_it() {
    // Without any keyword: `app.g` uses `app.internal.h` and the root `zed`, which `app.zed`
    // hides, so the copy's export prints `app.g` at the root, where `app.internal.h` can't be
    // used. Export's hint says to rename and try again; only the alang that made OLD can.
    let tmp = temp("y1-unprintable");
    let d = tmp.path();
    let old = old_image_with(d, IMAGE_VERSION, "(def zed (fn (x) x))", "");
    // `app.zed` is defined after `app.g`, so `app.g`'s `zed` is the root one.
    for text in [
        "(namespace app)\n(def internal.h (fn (x) x))\n(def g (fn (x) (internal.h (zed x))))\n",
        "(namespace app)\n(def zed (fn (x) x))\n",
    ] {
        let src = d.join("app.al");
        std::fs::write(&src, text).unwrap();
        let out = alang(&[
            "define",
            "--codebase",
            old.to_str().unwrap(),
            src.to_str().unwrap(),
        ]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        std::fs::remove_file(&src).unwrap();
    }
    edit(
        &old,
        &format!("PRAGMA user_version = {};", alang_store::KEYWORDS_SINCE - 1),
    );
    let before = std::fs::read(&old).unwrap();
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let ds: Vec<serde_json::Value> = err
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect();
    assert_eq!(ds.len(), 1, "{err}");
    assert_eq!(ds[0]["code"], "export.unprintable", "{err}");
    assert!(
        ds[0]["message"].as_str().unwrap().contains("`app.g` ("),
        "{err}"
    );
    assert_eq!(
        ds[0]["hint"].as_str().unwrap(),
        alang_store::UNPRINTABLE_MIGRATE_HINT
    );
    assert!(!new.exists(), "a refused migrate writes nothing");
    assert_eq!(files(d), ["old.alang"], "no temporaries are left");
    assert_eq!(std::fs::read(&old).unwrap(), before, "OLD is untouched");
}

// V8: format 11 marks images that may hold effect-law and conformance rows. A format-10 image
// holds neither, and reserves no word: `effect-law` and `conforms` head top-level forms only.

/// The format before V8's (11, effect laws and conformances): LR1's.
const PRE_V8: i64 = alang_store::LETREC_SINCE;

#[test]
fn an_image_from_before_v8_needs_migration_and_migrates_with_the_same_hashes() {
    let tmp = temp("pre-v8");
    let d = tmp.path();
    // `conforms` and `effect-law` stay ordinary names; a format-10 image also lacks the
    // `pending_conforms` table, which opening the copy creates.
    let src = "(def conforms (fn (x) x))\n(def effect-law 3)\n\
               (def use (fn () (conforms effect-law)))";
    let old = old_image_with(d, PRE_V8, src, "DROP TABLE pending_conforms;");
    let e = Codebase::open(&old)
        .err()
        .expect("an image from before V8 is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(
        e.message
            .contains(&format!("format {PRE_V8}, now {IMAGE_VERSION}")),
        "{}",
        e.message
    );
    let before: Vec<_> = {
        let c = Codebase::open_legacy(&old).unwrap();
        ["conforms", "effect-law", "use", "area"]
            .map(|n| c.view(n).unwrap().item.hash)
            .to_vec()
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let mut c = Codebase::open(&new).unwrap();
    let after: Vec<_> = ["conforms", "effect-law", "use", "area"]
        .map(|n| c.view(n).unwrap().item.hash)
        .to_vec();
    assert_eq!(after, before);
    assert_eq!(
        c.view("use").unwrap().source,
        "(def use (fn () (conforms effect-law)))"
    );
    assert_eq!(
        rusqlite::Connection::open(&new)
            .unwrap()
            .query_row("PRAGMA user_version", [], |r| r.get::<_, i64>(0))
            .unwrap(),
        IMAGE_VERSION
    );
    // The copy takes effect laws and conformances.
    c.define(V8_STORE).unwrap();
    c.define("(conforms with-memory-store Store)").unwrap();
    assert!(c.view("with-memory-store/put-get").is_ok());
}

// The same text as crates/alang-store/tests/conforms.rs STORE (test crates share no modules).
const V8_STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
  (law get-get (fn (k) (eq (get k) (get k)))))\n\
(data (List a) (Nil) (Cons a (List a)))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))";

#[test]
fn a_current_image_with_effect_laws_and_conformances_migrates_with_the_same_hashes() {
    let tmp = temp("v8-current");
    let d = tmp.path();
    let old = old_image_with(
        d,
        IMAGE_VERSION,
        &format!("{V8_STORE}\n(conforms with-memory-store Store)"),
        "",
    );
    let rows = [
        "Store",
        "Store/put-get",
        "Store/get-get",
        "with-memory-store/put-get",
        "with-memory-store/get-get",
    ];
    let before: Vec<_> = {
        let c = Codebase::open(&old).unwrap();
        rows.map(|n| c.view(n).unwrap().item.hash).to_vec()
    };
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let c = Codebase::open(&new).unwrap();
    let after: Vec<_> = rows.map(|n| c.view(n).unwrap().item.hash).to_vec();
    assert_eq!(after, before);
    assert_eq!(
        c.view("with-memory-store/put-get").unwrap().source,
        "(conforms with-memory-store Store put-get)"
    );
    assert!(c.todo().unwrap().is_empty());
}
