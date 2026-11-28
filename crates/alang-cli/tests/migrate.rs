//! `alang migrate`: copying an image made by an older alang into the current format: format 0
//! (before effect rows, V3 plan A15), format 1 (before user effects, V7 plan H12), format 2
//! (before Bytes literals, B1) and format 3 (before N4's net prelude group and builtins).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use alang_store::{Codebase, Kind, LockState};

const LEGACY: &str = include_str!("../../alang-store/tests/fixtures/legacy-v0.sql");

fn temp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alang-migrate-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// An image in the format before V3, built from the fixture's SQL dump.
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

#[test]
fn an_old_image_is_refused_with_the_migrate_hint() {
    let d = temp("refused");
    let old = legacy_image(&d);
    let out = alang(&["eval", "--codebase", old.to_str().unwrap(), "1"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("store.needs_migration"), "{err}");
    assert!(err.contains("alang migrate"), "{err}");
}

#[test]
fn serve_refuses_an_old_image_with_the_migrate_hint() {
    let d = temp("serve-refused");
    let old = legacy_image(&d);
    let out = alang(&["serve", "--codebase", old.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let first: serde_json::Value =
        serde_json::from_str(err.lines().next().unwrap()).unwrap_or_else(|e| panic!("{e}: {err}"));
    assert_eq!(first["code"], "store.needs_migration", "{err}");
    assert!(err.contains("alang migrate"), "{err}");
}

#[test]
fn migrate_copies_everything_into_the_new_format() {
    let d = temp("copy");
    let old = legacy_image(&d);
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
    assert!(
        stdout.contains("todo law geo.loud: spec.effectful_property"),
        "{stdout}"
    );
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "the old file is untouched"
    );
    assert_eq!(
        files(&d),
        ["new.alang", "old.alang"],
        "no temporaries are left"
    );

    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    // The same names, with the same sources (an export modulo hashes). `n.sources()` itself
    // refuses while `geo.loud` is in todo, as export does.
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
    // Rows now show.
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
    // The lock was fresh, so it is still locked, at its new member; the note was fresh, so it
    // is not stale. Their dates and texts carry over.
    let (ol, nl) = (o.locks().unwrap(), n.locks().unwrap());
    assert_eq!(nl.len(), 1, "{nl:?}");
    assert_eq!(nl[0].state, LockState::Locked);
    assert_eq!(
        (&nl[0].name, &nl[0].locked_at, &nl[0].source),
        (&ol[0].name, &ol[0].locked_at, &ol[0].source)
    );
    assert_ne!(nl[0].at, ol[0].at, "re-pointed at the new hash");
    let (on, nn) = (o.notes("geo.area").unwrap(), n.notes("geo.area").unwrap());
    assert_eq!(nn.len(), 1);
    assert!(!nn[0].stale);
    assert_eq!(
        (nn[0].id, &nn[0].text, &nn[0].created),
        (on[0].id, &on[0].text, &on[0].created)
    );
    // The library came along with its recorded source, and its state is the new hashing's.
    let libs = n.libs().unwrap();
    assert_eq!(libs.len(), 1);
    assert_eq!(
        (libs[0].mount.as_str(), libs[0].source.as_str()),
        ("lib.std", "builtin")
    );
    assert_eq!(libs[0].state, n.state_hash("lib.std").unwrap());
    assert_ne!(libs[0].state, o.libs().unwrap()[0].state);
    // The IO law is stored, in todo; nothing else is.
    let todo = n.todo().unwrap();
    assert_eq!(todo.len(), 1, "{todo:?}");
    assert_eq!(
        (todo[0].kind, todo[0].name.as_str()),
        (Kind::Law, "geo.loud")
    );
    assert!(todo[0].reason.starts_with("spec.effectful_property"));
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
    let d = temp("exists");
    let old = legacy_image(&d);
    let new = d.join("new.alang");
    std::fs::write(&new, b"").unwrap();
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("import.codebase_exists"));
    assert_eq!(std::fs::read(&new).unwrap(), b"");
}

#[test]
fn migrate_needs_an_old_file() {
    let d = temp("missing");
    let out = alang(&[
        "migrate",
        d.join("nothing.alang").to_str().unwrap(),
        d.join("new.alang").to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cli.no_codebase"));
    assert!(files(&d).is_empty());
}

#[test]
fn a_pending_todo_fails_the_migration_and_leaves_nothing_behind() {
    let d = temp("todo");
    let old = legacy_image(&d);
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
    assert_eq!(files(&d), ["old.alang"]);
}

#[test]
fn usage_needs_two_paths() {
    let out = alang(&["migrate", "only-one.alang"]);
    assert_eq!(out.status.code(), Some(2));
}

/// Runs `sql` against the legacy image at `p`.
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
    let d = temp("drifted");
    let old = legacy_image(&d);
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

#[test]
fn a_fresh_note_inside_a_library_is_re_pointed() {
    let d = temp("libnote");
    let old = legacy_image(&d);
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
    let d = temp("diff");
    let old = legacy_image(&d);
    // Without the IO law, nothing lands in todo, so the new image exports.
    edit(
        &old,
        "DELETE FROM names WHERE kind = 'law' AND name = 'geo.loud';",
    );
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
    // `alang export` refuses an old image; migrate exports it by this same code path.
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
    let d = temp("workdir");
    let old = legacy_image(&d);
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
    assert_eq!(files(&d), ["new.alang.migrate", "old.alang"]);
}

#[test]
fn import_reports_what_it_put_in_todo() {
    let d = temp("import-todo");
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

#[test]
fn a_current_image_with_an_assumption_and_a_pure_user_migrates() {
    let dir = temp("assume");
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
    assert_eq!(c.assumptions().unwrap().len(), 1);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The guide's own `List` is structurally std's `List`, so it shares that type's member. An
/// image that passes one to a std function migrates: the import checks the user's `List` as
/// std's type, as the image did (std's names are the library's, user code prints its own).
#[test]
fn a_users_list_shared_with_std_migrates() {
    let d = temp("shared-list");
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
    // current (format 4): migrate accepts it and copies it, as for any other current image.
    let dir = temp("twin-effects");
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
    let _ = std::fs::remove_dir_all(&dir);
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
fn a_v1_image_migrates_with_every_hash_unchanged() {
    let d = temp("v1");
    let old = d.join("old.alang");
    rusqlite::Connection::open(&old)
        .unwrap()
        .execute_batch(LEGACY_V1)
        .unwrap();
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    for kind in Kind::ALL {
        let a = names_of(&o, kind);
        let b = names_of(&n, kind);
        assert_eq!(a, b, "{kind:?} names and hashes survive");
    }
    assert!(
        names_of(&n, Kind::Term)
            .iter()
            .any(|(n, _, _)| n == "lonely")
    );
    // Locks and notes come along (the fixture has one of each), still fresh.
    let (ol, nl) = (o.locks().unwrap(), n.locks().unwrap());
    assert!(!nl.is_empty());
    assert_eq!(nl.len(), ol.len());
    assert_eq!(nl[0].state, LockState::Locked);
    assert_eq!((&nl[0].name, &nl[0].at), (&ol[0].name, &ol[0].at));
    let nn = n.notes("geo.area").unwrap();
    assert_eq!(nn.len(), 1);
    assert!(!nn[0].stale);
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn a_reserved_name_in_an_old_image_is_named_by_migrate() {
    let d = temp("v1-reserved");
    let old = d.join("old.alang");
    let c = rusqlite::Connection::open(&old).unwrap();
    c.execute_batch(LEGACY_V1).unwrap();
    // H4: `handle` is now a keyword. The term's group bytes don't contain its name, so renaming in SQL
    // gives exactly the image an older alang would have made for `(def handle 1)`.
    c.execute_batch(
        "UPDATE names SET name = 'handle', source = '(def handle 1)' WHERE kind = 'term' AND name = 'lonely';
         UPDATE members SET display_name = 'handle', source = '(def handle 1)' WHERE display_name = 'lonely';",
    )
    .unwrap();
    drop(c);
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
    assert!(err.contains("older alang"), "{err}");
    assert!(!new.exists(), "a failed migrate leaves no new image");
    assert_eq!(files(&d), ["old.alang"], "no temporaries are left");
    let _ = std::fs::remove_dir_all(&d);
}

/// Migrates the v1 fixture after `sql`, expecting it to fail and leave only the old image; the
/// diagnostics on stderr, parsed.
fn v1_migrate_fails(tag: &str, sql: &str) -> Vec<serde_json::Value> {
    let d = temp(tag);
    let old = d.join("old.alang");
    let c = rusqlite::Connection::open(&old).unwrap();
    c.execute_batch(LEGACY_V1).unwrap();
    c.execute_batch(sql).unwrap();
    drop(c);
    let new = d.join("new.alang");
    let out = alang(&["migrate", old.to_str().unwrap(), new.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(files(&d), ["old.alang"], "a failed migrate leaves nothing");
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    let _ = std::fs::remove_dir_all(&d);
    err.lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("{e}: {err}")))
        .collect()
}

#[test]
fn a_reserved_parameter_name_in_an_old_image_is_located_by_migrate() {
    let src = "(def geo.fastarea (fn (handle) (geo.area handle)))";
    let ds = v1_migrate_fails(
        "v1-reserved-param",
        &format!(
            "UPDATE names SET source = '{src}' WHERE name = 'geo.fastarea';
             UPDATE members SET source = '{src}' WHERE display_name = 'geo.fastarea';"
        ),
    );
    let d = &ds[0];
    assert_eq!(d["code"], "parse.reserved_word", "{ds:?}");
    assert_eq!(d["path"], "geo.fastarea/body/param[0]", "{ds:?}");
    let msg = d["message"].as_str().unwrap();
    assert!(
        msg.contains("geo.fastarea") && msg.contains("`handle`"),
        "{msg}"
    );
    assert!(
        d["hint"].as_str().unwrap().contains("older alang"),
        "{ds:?}"
    );
}

#[test]
fn a_reserved_qualified_name_in_an_old_image_is_named_by_migrate() {
    // `geo.handle` is stored qualified, so it exports; it is the import of `(def handle 1)`
    // under `(namespace geo)` that refuses it.
    let ds = v1_migrate_fails(
        "v1-reserved-qualified",
        "UPDATE names SET name = 'geo.handle', source = '(def geo.handle 1)' \
           WHERE kind = 'term' AND name = 'lonely';
         UPDATE members SET display_name = 'geo.handle', source = '(def geo.handle 1)' \
           WHERE display_name = 'lonely';",
    );
    let d = ds
        .iter()
        .find(|d| d["code"] == "parse.reserved_word")
        .unwrap_or_else(|| panic!("{ds:?}"));
    assert!(
        d["message"].as_str().unwrap().contains("`handle`"),
        "{ds:?}"
    );
    assert!(
        d["hint"].as_str().unwrap().contains("older alang"),
        "{ds:?}"
    );
}

#[test]
fn migrate_refuses_an_image_from_a_newer_alang() {
    let ds = v1_migrate_fails("newer", "PRAGMA user_version = 5;");
    assert_eq!(ds[0]["code"], "store.newer_image", "{ds:?}");
    let msg = ds[0]["message"].as_str().unwrap();
    assert!(msg.contains("format 5") && msg.contains("up to 4"), "{msg}");
}

/// A format-2 image (before B1's Bytes literals) at `dir/old.alang`: a current image without
/// Bytes literals, stamped with format 2. It has a data type, a term using it, a namespaced term,
/// a spec and a law, besides std; `sql` runs on it afterwards.
fn v2_image(dir: &Path, sql: &str) -> PathBuf {
    v2_image_with(dir, "", sql)
}

/// `v2_image` with `extra` defined too.
fn v2_image_with(dir: &Path, extra: &str, sql: &str) -> PathBuf {
    old_image_with(dir, 2, extra, sql)
}

/// A format-3 image (before N4): `v2_image_with`'s image stamped with format 3 instead, without
/// std and without the net prelude group (NetError), which no format-3 image has. std is removed
/// because the embedded std is this alang's, which may use NetError (std.net) where a format-3
/// image's std could not; stripping the group under it would leave a dangling reference.
fn v3_image_with(dir: &Path, extra: &str, sql: &str) -> PathBuf {
    old_image_with(dir, 3, extra, sql)
}

/// `v2_image_with` in image format `format`. For format 3, std is removed and the net prelude
/// group's rows are deleted (`v3_image_with`).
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
    if format == 3 {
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
    if format == 3 {
        let net = alang_store::net_prelude_hash().0.to_vec();
        // A format-3 image has nothing that refers to NetError: if a current name did, deleting
        // the group would make an image no alang wrote (migrate fails on the missing group).
        let users: Vec<String> = c
            .prepare(
                "SELECT n.name FROM deps d JOIN names n ON n.hash = d.from_hash \
                 AND n.idx = d.from_idx WHERE d.to_hash = ?1",
            )
            .unwrap()
            .query_map([&net], |r| r.get(0))
            .unwrap()
            .map(Result::unwrap)
            .collect();
        assert!(users.is_empty(), "these names use NetError: {users:?}");
        for t in ["members", "groups"] {
            c.execute(&format!("DELETE FROM {t} WHERE hash = ?1"), [&net])
                .unwrap();
        }
    }
    c.execute_batch(sql).unwrap();
    p
}

/// How many `groups` rows the net prelude group has in the image at `p` (0 or 1).
fn net_group_rows(p: &Path) -> i64 {
    rusqlite::Connection::open(p)
        .unwrap()
        .query_row(
            "SELECT COUNT(*) FROM groups WHERE hash = ?1",
            [alang_store::net_prelude_hash().0.to_vec()],
            |r| r.get(0),
        )
        .unwrap()
}

#[test]
fn a_format_3_image_migrates_with_every_hash_unchanged() {
    let d = temp("v3");
    let old = v3_image_with(&d, "", "");
    assert_eq!(net_group_rows(&old), 0);
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    for kind in Kind::ALL {
        assert_eq!(
            names_of(&o, kind),
            names_of(&n, kind),
            "{kind:?} names and hashes survive"
        );
    }
    for name in ["area", "geo.grow"] {
        assert!(names_of(&n, Kind::Term).iter().any(|(n, _, _)| n == name));
    }
    assert!(
        !names_of(&o, Kind::Term)
            .iter()
            .any(|(n, _, _)| n.starts_with("lib.std.")),
        "the fixture has no std"
    );
    // NEW has the net prelude group; OLD is untouched.
    let g = n.data_group(&alang_store::net_prelude_hash()).unwrap();
    assert_eq!(g.len(), 1);
    assert_eq!(g[0].ctors.len(), 9);
    assert_eq!(net_group_rows(&old), 0);
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_names_that_are_now_net_builtins() {
    // N4 plan A16: `tcp-read` and `tcp-accept` are now built-ins, `Conn` and `Listener` built-in
    // types, and `NetError` with its constructors `Closed` and `Busy` prelude names. So a
    // top-level term, effect operation, type or constructor with one of these names clashes, and
    // a namespaced name ending in one (`geo.Listener`, `geo.Busy`) is reserved. This alang
    // refuses them all, so they are defined under other names and renamed in SQL (a group's
    // bytes hold its constructors' and operations' names but not its own name).
    let d = temp("v3-net-builtins");
    let rename = |kind: &str, from: &str, to: &str, src: &str| {
        format!(
            "UPDATE names SET name = '{to}', source = '{src}' WHERE kind = '{kind}' AND name = '{from}';\n\
             UPDATE members SET display_name = '{to}', source = '{src}' WHERE display_name = '{from}';\n"
        )
    };
    let sql = [
        rename("term", "side", "tcp-read", "(def tcp-read 2)"),
        rename("data", "Cone", "Conn", "(data Conn (Cn Int))"),
        rename("data", "NetErrox", "NetError", "(data NetError (Nx Int))"),
        rename(
            "data",
            "geo.Listenex",
            "geo.Listener",
            "(data geo.Listener (Lx Int))",
        ),
    ]
    .concat();
    let old = v3_image_with(
        &d,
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
    let msg = prelude_conflict(&d, &old);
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
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_names_a_single_prelude_constructor_clash_as_a_prelude_name() {
    let d = temp("v3-net-ctor");
    let old = v3_image_with(&d, "(data Door (Clozed))", "");
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "data", "Door", b"Clozed", b"Closed");
    drop(c);
    let msg = prelude_conflict(&d, &old);
    assert!(
        msg.contains("define constructor `Closed` of `Door`, which is now a prelude name"),
        "{msg}"
    );
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn opening_a_format_3_image_needs_migration() {
    use std::os::unix::fs::PermissionsExt;
    let d = temp("v3-open");
    let old = v3_image_with(&d, "", "");
    let before = std::fs::read(&old).unwrap();
    let e = Codebase::open(&old)
        .err()
        .expect("a format-3 image is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(e.message.contains("format 3, now 4"), "{}", e.message);
    assert_eq!(
        std::fs::read(&old).unwrap(),
        before,
        "refusing writes nothing"
    );
    // Read-only, it is refused the same way before anything is written, not with an internal
    // SQLite error from installing the net prelude group.
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o444)).unwrap();
    let writable = std::fs::OpenOptions::new().write(true).open(&old).is_ok();
    if writable {
        eprintln!("note: running as root, so the read-only open is not tested");
    } else {
        let e = Codebase::open(&old)
            .err()
            .expect("a format-3 image is refused");
        assert_eq!(e.code, "store.needs_migration", "{e:?}");
    }
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o644)).unwrap();
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn a_v2_image_migrates_with_every_hash_unchanged() {
    let d = temp("v2");
    let old = v2_image(&d, "");
    let e = Codebase::open(&old).err().expect("a v2 image is refused");
    assert_eq!(e.code, "store.needs_migration");
    assert!(e.message.contains("format 2, now 4"), "{}", e.message);
    let new = d.join("new.alang");
    migrate_ok(&old, &new);
    let o = Codebase::open_legacy(&old).unwrap();
    let n = Codebase::open(&new).unwrap();
    for kind in Kind::ALL {
        assert_eq!(
            names_of(&o, kind),
            names_of(&n, kind),
            "{kind:?} names and hashes survive"
        );
    }
    for name in ["area", "geo.grow", "lib.std.list.length"] {
        assert!(names_of(&n, Kind::Term).iter().any(|(n, _, _)| n == name));
    }
    assert!(
        names_of(&n, Kind::Data)
            .iter()
            .any(|(n, _, _)| n == "Shape")
    );
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_an_image_whose_names_are_now_builtins() {
    // B1 spec §11: `round` and `bit-and` are now built-ins. The term groups' bytes don't contain
    // their names, so renaming in SQL gives the image an older alang would have made.
    let d = temp("v2-builtins");
    let old = v2_image(
        &d,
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
    assert_eq!(files(&d), ["old.alang"], "no temporaries are left");
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_names_a_single_builtin_clash_in_the_singular() {
    let d = temp("v2-builtin");
    let old = v2_image(
        &d,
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
    assert_eq!(files(&d), ["old.alang"]);
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn a_namespaced_pow_migrates() {
    // Float power is `powf`, so `pow` is not a B1 name: `num.pow` (like std's `lib.std.int.pow`)
    // migrates.
    let d = temp("v2-namespaced-pow");
    let old = v2_image(
        &d,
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
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_namespaced_names_that_end_in_a_builtin() {
    // `resolve::reserved`: a namespaced name may not end in a built-in name, so the import would
    // refuse each of these once B1's built-ins exist. Library names (std's) are left out. This
    // alang refuses them too, so they are defined under other names and renamed in SQL.
    let d = temp("v2-namespaced-builtins");
    let old = v2_image_with(
        &d,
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
    let msg = prelude_conflict(&d, &old);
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
    let _ = std::fs::remove_dir_all(&d);
}

/// Replaces the one occurrence of `from` in the bytes of the group named `(kind, name)` with
/// `to` (the same length), and re-hashes it: every column holding the old hash then holds the
/// new one. This makes the image an older alang would have written for the patched source. The
/// re-hash is needed, not tidiness: loading a group checks its bytes against its hash, so
/// migrate's up-front check would otherwise fail with `internal` (a corrupt group).
fn patch_group(c: &rusqlite::Connection, kind: &str, name: &str, from: &[u8], to: &[u8]) {
    assert_eq!(from.len(), to.len());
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
    patched[hits[0]..hits[0] + to.len()].copy_from_slice(to);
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
    let d = temp("v2-builtin-op");
    let old = v2_image_with(
        &d,
        "(effect Logger (lgx : (-> String Unit)) (note : (-> Unit)))",
        "",
    );
    let c = rusqlite::Connection::open(&old).unwrap();
    patch_group(&c, "effect", "Logger", b"lgx", b"log");
    drop(c);
    let msg = prelude_conflict(&d, &old);
    assert!(
        msg.contains("define operation `log` of `Logger`, which is now a built-in"),
        "{msg}"
    );
    assert!(!msg.contains("note"), "{msg}");
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_a_data_type_that_is_now_a_builtin_type() {
    // `Bytes` is a built-in type since B1. A data group's bytes don't contain its name, so
    // renaming in SQL gives the image an older alang would have made for `(data Bytes (B Int))`.
    let d = temp("v2-builtin-type");
    let old = v2_image_with(
        &d,
        "(data Blob (B Int))",
        "UPDATE names SET name = 'Bytes', source = '(data Bytes (B Int))' WHERE kind = 'data' AND name = 'Blob';
         UPDATE members SET display_name = 'Bytes', source = '(data Bytes (B Int))' WHERE display_name = 'Blob';
         UPDATE names SET name = 'round', source = '(def round 2)' WHERE kind = 'term' AND name = 'side';
         UPDATE members SET display_name = 'round', source = '(def round 2)' WHERE display_name = 'side';",
    );
    let msg = prelude_conflict(&d, &old);
    assert!(
        msg.contains("define type `Bytes`, term `round`, which are now built-ins"),
        "{msg}"
    );
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_an_effect_named_like_a_builtin_type() {
    // A top-level `(effect Bytes ...)` would be refused by the import (`resolve.duplicate_type`).
    // An effect group's bytes don't contain its name, so renaming in SQL gives the image an older
    // alang would have made.
    let d = temp("v2-builtin-effect");
    let old = v2_image_with(
        &d,
        "(effect Blobfx (ping : (-> Unit)))",
        "UPDATE names SET name = 'Bytes', source = '(effect Bytes (ping : (-> Unit)))' \
           WHERE kind = 'effect' AND name = 'Blobfx';
         UPDATE members SET display_name = 'Bytes', source = '(effect Bytes (ping : (-> Unit)))' \
           WHERE display_name = 'Blobfx';",
    );
    let msg = prelude_conflict(&d, &old);
    assert!(
        msg.contains("define effect `Bytes`, which is now a built-in"),
        "{msg}"
    );
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn migrate_refuses_a_library_name_that_ends_in_a_builtin() {
    // Migrate re-installs each library from the image's own bundle, and installing refuses a
    // name ending in a built-in (`resolve::reserved`): a third-party `lib.geo.round` would fail
    // late. Its user can't rename it, only upgrade or remove the library.
    let d = temp("v2-builtin-lib");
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
    let old = v2_image(&d, "PRAGMA user_version = 4;");
    ok(alang(&[
        "lib",
        "install",
        "--codebase",
        old.to_str().unwrap(),
        bundle.to_str().unwrap(),
    ]));
    // A term group's bytes don't contain its name: renaming in SQL is what an older alang would
    // have installed from a bundle with `(def round ...)`.
    edit(
        &old,
        "UPDATE names SET name = 'lib.geo.round', source = '(def lib.geo.round (fn (x) (+ x 1)))' \
           WHERE kind = 'term' AND name = 'lib.geo.rnd';
         UPDATE members SET display_name = 'lib.geo.round', \
           source = '(def lib.geo.round (fn (x) (+ x 1)))' WHERE display_name = 'lib.geo.rnd';
         PRAGMA user_version = 2;",
    );
    for f in [&dev, &src] {
        std::fs::remove_file(f).unwrap();
    }
    std::fs::remove_dir_all(&bundle).unwrap();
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
        msg.contains(
            "define term `lib.geo.round` (ends in `round`) in library `lib.geo`, \
             which ends in a built-in name"
        ),
        "{msg}"
    );
    // std is installed in this image too, and none of its names clash.
    assert!(!msg.contains("lib.std"), "{msg}");
    let hint = ds[0]["hint"].as_str().unwrap();
    assert!(
        hint.contains("upgrade or remove library `lib.geo` with the alang that wrote this image"),
        "{hint}"
    );
    assert!(!hint.contains("rename"), "{hint}");
    assert_eq!(files(&d), ["old.alang"], "nothing is written");
    let _ = std::fs::remove_dir_all(&d);
}
