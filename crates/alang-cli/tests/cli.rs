//! End-to-end tests of the `alang` binary.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const ALANG: &str = env!("CARGO_BIN_EXE_alang");

fn corpus(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../alang-interp/tests/corpus")
        .join(name)
}

/// A fresh temp dir for one test, removed when dropped.
fn temp_dir(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-cli-{tag}-"))
        .tempdir()
        .unwrap()
}

fn alang(args: &[&str]) -> Output {
    // A generous check budget, so a slow machine never turns a verdict into `unchecked`.
    Command::new(ALANG)
        .args(args)
        .env("ALANG_CHECK_TIME_MS", "60000")
        .output()
        .unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// A codebase with acceptance A (`gadt.alang`) defined in it.
fn gadt_codebase(tag: &str) -> (tempfile::TempDir, String) {
    let dir = temp_dir(tag);
    let db = dir.path().join("code.db").to_string_lossy().into_owned();
    let src = corpus("gadt.alang");
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    (dir, db)
}

#[test]
fn defining_an_existing_name_hints_at_alang_update() {
    let (tmp, db) = gadt_codebase("exists");
    let dir = tmp.path();
    std::fs::write(dir.join("again.al"), "(def eval (fn (e) e))").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("again.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1));
    let d: serde_json::Value = serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
    assert_eq!(d["code"], "store.name_exists");
    assert_eq!(
        d["hint"],
        "use update to replace it (on the command line: alang update NAME FILE)"
    );
}

#[test]
fn defining_a_second_spec_for_a_target_hints_at_alang_update() {
    let tmp = temp_dir("spec-exists");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    std::fs::write(
        dir.join("a.al"),
        "(def double (fn (n) (+ n n)))\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))",
    )
    .unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("a.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    std::fs::write(
        dir.join("b.al"),
        "(spec double : (-> Int Int) (prop other (fn (n) (eq (double n) (+ n n)))))",
    )
    .unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("b.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1));
    let d: serde_json::Value = serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
    assert_eq!(d["code"], "store.name_exists");
    assert_eq!(
        d["hint"],
        "use update to replace it (on the command line: alang update NAME FILE)"
    );
}

#[test]
fn define_prints_each_item() {
    let tmp = temp_dir("define");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = corpus("gadt.alang");
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(
        stdout(&o),
        "(Expr a)\n\
         eval : (forall (t) (-> (Expr t) t))\n\
         program : (Expr Int)\n\
         main : (-> Unit (! [io exn] Unit))\n"
    );
    // Defining the same names again is an error, reported as JSON.
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1));
    for line in stderr(&o).lines() {
        let v: serde_json::Value = serde_json::from_str(line).unwrap();
        assert!(v["code"].as_str().unwrap().starts_with("store."), "{line}");
    }
}

/// An annotated arrow written without `!` whose stored type has a row is marked (Q1).
#[test]
fn define_marks_an_inferred_effect_row() {
    let tmp = temp_dir("define-inferred");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("fizz.alang");
    std::fs::write(
        &src,
        "(def fizz : (-> Int String) (fn (n) (if (eq (% n 3) 0) \"Fizz\" (show n))))\n",
    )
    .unwrap();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(
        stdout(&o).lines().next(),
        Some(
            "fizz : (-> Int (! [exn] String))  ; effects inferred: an arrow written without ! \
             constrains nothing"
        )
    );
}

/// A `main` that leaves a declared effect unhandled is defined, with a warning line after
/// the item lines (Q1).
#[test]
fn define_warns_when_main_leaves_an_effect_unhandled() {
    let tmp = temp_dir("define-main-unhandled");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("walk.alang");
    std::fs::write(
        &src,
        "(effect Walk (step : (-> Unit)))\n(def main (fn () (step)))\n",
    )
    .unwrap();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let out = stdout(&o);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "effect Walk", "{out}");
    assert!(lines[1].starts_with("main : "), "{out}");
    assert!(
        lines[2].starts_with("warning effect.main_unhandled: `main` performs Walk"),
        "{out}"
    );
}

#[test]
fn eval_prints_value_and_type() {
    let (_dir, db) = gadt_codebase("eval");
    let o = alang(&["eval", "--codebase", &db, "(eval (Add (Lit 40) (Lit 2)))"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), "42 : Int\n");
    // The program's output goes straight to stdout, before the value.
    let o = alang(&["eval", "--codebase", &db, "(main unit)"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let want = std::fs::read_to_string(corpus("gadt.out")).unwrap();
    assert_eq!(stdout(&o), format!("{want}unit : Unit\n"));
}

#[test]
fn eval_exit_sets_the_status() {
    let (_dir, db) = gadt_codebase("exit");
    let o = alang(&["eval", "--codebase", &db, "(exit 7)"]);
    assert_eq!(o.status.code(), Some(7), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), "");
    let o = alang(&["eval", "--codebase", &db, "(exit 300)"]);
    assert_eq!(o.status.code(), Some(255));
}

#[test]
fn a_type_error_is_status_1_with_json() {
    let (_dir, db) = gadt_codebase("type-error");
    let o = alang(&["eval", "--codebase", &db, "(+ 1 true)"]);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(stdout(&o), "");
    let err = stderr(&o);
    let first = err.lines().next().expect("a diagnostic line");
    let v: serde_json::Value = serde_json::from_str(first).unwrap();
    assert_eq!(v["code"], "type.mismatch");
}

#[test]
fn a_fault_is_status_101() {
    let (_dir, db) = gadt_codebase("fault");
    let o = alang(&["eval", "--codebase", &db, "(/ 1 0)"]);
    assert_eq!(o.status.code(), Some(101));
    let v: serde_json::Value = serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
    assert_eq!(v["code"], "eval.div_by_zero");
}

#[test]
fn build_makes_a_binary_that_runs() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping build_makes_a_binary_that_runs");
        return;
    }
    let (tmp, db) = gadt_codebase("build");
    let dir = tmp.path();
    let out = dir.join("gadt");
    let o = alang(&[
        "build",
        "--codebase",
        &db,
        "--main",
        "main",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let binary = PathBuf::from(stdout(&o).trim_end());
    assert!(binary.is_absolute());
    let run = Command::new(&binary).output().unwrap();
    assert_eq!(run.status.code(), Some(0));
    let want = std::fs::read_to_string(corpus("gadt.out")).unwrap();
    assert_eq!(stdout(&run), want);
}

#[test]
fn usage_errors_are_status_2() {
    for args in [
        &[][..],
        &["frob", "--codebase", "x.db"][..],
        &["eval", "(+ 1 2)"][..],
        &["eval", "--codebase"][..],
        &["eval", "--codebase", "x.db"][..],
        &["build", "--codebase", "x.db", "--main", "main"][..],
        &["define", "--codebase", "x.db", "--bogus", "f.alang"][..],
        &["note", "--codebase", "x.db"][..],
        &["note", "add", "--codebase", "x.db", "eval"][..],
        &["note", "rm", "--codebase", "x.db", "eval", "abc"][..],
        &["eval", "--codebase", "x.db", "--docs", "1"][..],
        &["find", "--codebase", "x.db", "-o", "z", "a"][..],
    ] {
        let o = alang(args);
        assert_eq!(o.status.code(), Some(2), "args: {args:?}");
        assert!(stderr(&o).contains("usage:"), "args: {args:?}");
        assert_eq!(stdout(&o), "");
    }
}

#[test]
fn help_prints_usage_and_succeeds() {
    for flag in ["--help", "-h"] {
        let o = alang(&[flag]);
        assert_eq!(o.status.code(), Some(0), "{flag}");
        assert!(stdout(&o).contains("usage:"), "{flag}");
        assert_eq!(stderr(&o), "");
    }
    let o = alang(&["eval", "--help"]);
    assert_eq!(o.status.code(), Some(0));
    assert!(stdout(&o).contains("usage:"));
}

#[test]
fn guide_prints_the_agent_instructions() {
    let o = alang(&["guide"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), format!("{}\n", alang_mcp::INSTRUCTIONS));
    assert_eq!(stderr(&o), "");
    let o = alang(&["guide", "extra"]);
    assert_eq!(o.status.code(), Some(2));
    assert!(
        alang(&["--help"])
            .stdout
            .starts_with(b"usage:\n  alang guide\n")
    );
}

#[test]
fn eval_and_build_need_an_existing_codebase() {
    let tmp = temp_dir("no-codebase");
    let dir = tmp.path();
    let db = dir.join("missing.db");
    let db_s = db.to_string_lossy().into_owned();
    let flag = format!("--codebase={db_s}");
    for args in [
        vec!["eval", "--codebase", &db_s, "1"],
        vec!["eval", &flag, "1"],
        vec!["build", "--codebase", &db_s, "--main", "main", "-o", "out"],
    ] {
        let o = alang(&args);
        assert_eq!(o.status.code(), Some(1), "{args:?}");
        let v: serde_json::Value =
            serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
        assert_eq!(v["code"], "cli.no_codebase", "{args:?}");
        assert!(!db.exists(), "{args:?} created the codebase");
    }
    // `define` creates one, and `--codebase=` works for it too.
    let src = dir.join("one.alang");
    std::fs::write(&src, "(def one 1)").unwrap();
    let o = alang(&["define", &flag, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert!(db.exists());
    let o = alang(&["eval", &flag, "(+ one 1)"]);
    assert_eq!(stdout(&o), "2 : Int\n");
}

#[test]
fn a_printing_splice_is_refused_with_splice_io() {
    let tmp = temp_dir("splice-io");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("k.alang");
    std::fs::write(
        &src,
        "(def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))",
    )
    .unwrap();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let o = alang(&["eval", "--codebase", &db, "k"]);
    assert_eq!(o.status.code(), Some(101), "stderr: {}", stderr(&o));
    assert!(stderr(&o).contains("splice.io"), "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
}

#[test]
fn build_refuses_to_overwrite_the_codebase() {
    let (tmp, db) = gadt_codebase("build-clobber");
    let dir = tmp.path();
    for out in [
        db.clone(),
        format!("{db}-wal"),
        dir.to_string_lossy().into_owned(),
    ] {
        let o = alang(&["build", "--codebase", &db, "--main", "main", "-o", &out]);
        assert_eq!(o.status.code(), Some(1), "{out}");
        let v: serde_json::Value =
            serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
        assert_eq!(v["code"], "build.bad_output", "{out}");
    }
    let o = alang(&["eval", "--codebase", &db, "(eval (Lit 1))"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
}

/// Every name with its hash and type, for comparing two codebases.
fn snapshot(db: &str) -> Vec<(String, String, String)> {
    let cb = alang_store::Codebase::open(db).unwrap();
    cb.ls("")
        .unwrap()
        .into_iter()
        .map(|i| (i.name, i.hash.to_string(), i.type_text))
        .collect()
}

/// Defines `prog` into a fresh image under `dir`, exports it, imports the tree into a second fresh
/// image, and asserts the two images list the same names, hashes and types and that re-exporting
/// gives byte-identical files. Returns the first exported tree.
fn round_trip(dir: &Path, stem: &str, prog: &Path) -> String {
    let p = |name: String| dir.join(name).to_string_lossy().into_owned();
    let db = p(format!("{stem}.db"));
    let o = alang(&["define", "--codebase", &db, prog.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{stem}: {}", stderr(&o));
    let tree = p(format!("{stem}-src"));
    let o = alang(&["export", "--codebase", &db, &tree]);
    assert_eq!(o.status.code(), Some(0), "{stem}: {}", stderr(&o));
    let db2 = p(format!("{stem}2.db"));
    let o = alang(&["import", "--codebase", &db2, &tree]);
    assert_eq!(o.status.code(), Some(0), "{stem}: {}", stderr(&o));
    assert_eq!(snapshot(&db), snapshot(&db2), "{stem}");
    let tree2 = p(format!("{stem}-src2"));
    let o = alang(&["export", "--codebase", &db2, &tree2]);
    assert_eq!(o.status.code(), Some(0), "{stem}: {}", stderr(&o));
    assert_eq!(
        tree_files(Path::new(&tree)),
        tree_files(Path::new(&tree2)),
        "{stem}"
    );
    tree
}

/// Every corpus program survives export then import with identical names, hashes and types, and
/// re-exporting gives byte-identical files.
#[test]
fn export_import_round_trips_the_corpus() {
    let tmp = temp_dir("roundtrip");
    let dir = tmp.path();
    let corpus_dir = corpus("");
    let mut programs: Vec<_> = std::fs::read_dir(&corpus_dir)
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "alang"))
        .collect();
    programs.sort();
    assert!(programs.len() >= 11, "{programs:?}");
    assert!(
        programs.iter().any(|p| p.ends_with("namespaces.alang")),
        "{programs:?}"
    );
    for prog in programs {
        let stem = prog.file_stem().unwrap().to_string_lossy().into_owned();
        let tree = round_trip(dir, &stem, &prog);
        if stem == "namespaces" {
            for rel in ["terms/geo/area.al", "types/geo/Shape.al"] {
                let text = std::fs::read_to_string(Path::new(&tree).join(rel)).unwrap();
                assert!(text.starts_with("(namespace geo)\n"), "{rel}: {text}");
            }
        }
    }
}

/// Forms wider than 80 columns (a def with match and let, a handle, a data type with several
/// constructors, a spec with several props) export as multi-line pretty text, and that text
/// imports to the same hashes and re-exports byte-identically (PP1).
#[test]
fn export_import_round_trips_wrapped_forms() {
    let tmp = temp_dir("roundtrip-wrapped");
    let dir = tmp.path();
    let prog = dir.join("wide.alang");
    std::fs::write(
        &prog,
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (data Shape (Circle Int) (Rect Int Int) (Triangle Int Int Int) (Polygon (List Int)) (Blank))\n\
         (def sum-list (fn (xs) (match xs ((Nil) 0) ((Cons x r) (+ x (sum-list r))))))\n\
         (def shape-score (fn (s) (match s \
           ((Circle r) (let ((area (* 3 (* r r))) (perimeter (* 6 r))) (+ area perimeter))) \
           ((Rect w h) (let ((area (* w h)) (perimeter (* 2 (+ w h)))) (+ area perimeter))) \
           ((Triangle a b c) (+ a (+ b c))) ((Polygon xs) (sum-list xs)) ((Blank) 0))))\n\
         (effect Counter (bump : (-> Int Int)))\n\
         (def run-counter-from (fn (start f) (handle (f) \
           (bump (n k) (k (+ n start))) (return (x) (+ x 1000)))))\n\
         (spec sum-list : (-> (List Int) Int) \
           (prop singleton-is-itself (fn (x) (eq (sum-list (Cons x (Nil))) x))) \
           (prop cons-adds-the-head (fn (x xs) (eq (sum-list (Cons x xs)) (+ x (sum-list xs))))))\n",
    )
    .unwrap();
    let tree = round_trip(dir, "wide", &prog);
    for rel in [
        "types/Shape.al",
        "terms/shape-score.al",
        "terms/run-counter-from.al",
        "specs/sum-list.al",
    ] {
        let text = std::fs::read_to_string(Path::new(&tree).join(rel)).unwrap();
        assert!(text.trim_end().lines().count() > 1, "{rel}: {text}");
        assert!(text.lines().all(|l| l.len() <= 80), "{rel}: {text}");
    }
}

#[test]
fn import_refuses_an_existing_codebase_and_leaves_none_on_error() {
    let (tmp, db) = gadt_codebase("import-refuse");
    let dir = tmp.path();
    let tree = dir.join("src").to_string_lossy().into_owned();
    assert_eq!(
        alang(&["export", "--codebase", &db, &tree]).status.code(),
        Some(0)
    );
    // Importing over an existing file is refused.
    let o = alang(&["import", "--codebase", &db, &tree]);
    assert_eq!(o.status.code(), Some(1));
    assert!(
        stderr(&o).contains("import.codebase_exists"),
        "{}",
        stderr(&o)
    );
    // A type error in one file: nothing is left behind.
    std::fs::write(
        dir.join("src/terms/program.al"),
        "(def program (+ 1 true))\n",
    )
    .unwrap();
    let db2 = dir.join("new.db");
    let o = alang(&["import", "--codebase", db2.to_str().unwrap(), &tree]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("type."), "{}", stderr(&o));
    assert!(!db2.exists());
    let leftovers: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().contains(".tmp-"))
        .collect();
    assert!(leftovers.is_empty(), "{leftovers:?}");
}

#[test]
fn export_needs_an_existing_codebase() {
    let tmp = temp_dir("export-missing");
    let dir = tmp.path();
    let db = dir.join("none.db").to_string_lossy().into_owned();
    let tree = dir.join("src").to_string_lossy().into_owned();
    let o = alang(&["export", "--codebase", &db, &tree]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("cli.no_codebase"), "{}", stderr(&o));
    assert!(!Path::new(&db).exists());
}

const SPEC_PROGRAM: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def rev-ref (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev-ref r) (Cons x (Nil)))))))
(def rev (fn (xs) xs))
(spec rev : (forall (a) (-> (List a) (List a))) (prop matches (fn (xs) (eq (rev xs) (rev-ref xs)))))
(law append-nil (fn (xs) (eq (append xs (Nil)) xs)))";

#[test]
fn check_reports_and_sets_the_status() {
    let tmp = temp_dir("check");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, SPEC_PROGRAM).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("rev/matches: failed"), "{}", stdout(&o));
    let o = alang(&["check", "--codebase", db]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("append-nil: passed"), "{}", stdout(&o));
    // A counterexample comes with the seed that reproduces it.
    let o = alang(&["check", "--codebase", db, "rev", "--seed", "5"]);
    let out = stdout(&o);
    let line = out.lines().find(|l| l.starts_with("rev/matches:")).unwrap();
    assert!(line.starts_with("rev/matches: failed with (Cons"), "{out}");
    assert!(line.ends_with(" (seed 5)"), "{out}");
    let o = alang(&[
        "check",
        "--codebase",
        db,
        "append-nil",
        "--trials",
        "20",
        "--seed",
        "3",
    ]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("append-nil: passed (sampled, 20 trials, seed 3)"),
        "{}",
        stdout(&o)
    );
    let o = alang(&[
        "check",
        "--codebase",
        db,
        "append-nil",
        "--trials",
        "1",
        "--seed",
        "99",
    ]);
    assert!(
        stdout(&o).contains("append-nil: passed (sampled, 1 trial, seed 99)"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["check", "--codebase", db, "no-such-name"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stderr(&o).contains("store.not_found"), "{}", stderr(&o));
}

#[test]
fn check_usage_errors_are_status_2() {
    let tmp = temp_dir("check-usage");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, SPEC_PROGRAM).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );
    for args in [
        vec!["check", "--codebase", db, "--seed", "-1"],
        vec!["check", "--codebase", db, "--trials", "0"],
        vec![
            "build",
            "--codebase",
            db,
            "--main",
            "m",
            "-o",
            "out",
            "--seed",
            "3",
        ],
        vec!["eval", "--codebase", db, "1", "--trials", "3"],
    ] {
        let o = alang(&args);
        assert_eq!(o.status.code(), Some(2), "{args:?}: {}", stderr(&o));
    }
}

/// Notes survive export then import with their ids, dates and staleness, and re-exporting gives
/// the same sidecars.
#[test]
fn export_import_keeps_notes() {
    let (tmp, db) = gadt_codebase("notes-roundtrip");
    let dir = tmp.path();
    {
        let mut cb = alang_store::Codebase::open(&db).unwrap();
        cb.note_add("eval", "evaluates a typed expression").unwrap();
        cb.note_add("eval", "## #9 not a header\n\\ backslash")
            .unwrap();
        cb.note_add("Expr", "a GADT").unwrap();
        cb.note_delete("eval", 1).unwrap();
        cb.note_add("program", "will go stale").unwrap();
        // Same type, `(Expr Int)`, so `main` re-checks and moves, and todo stays empty.
        cb.update("program", "(def program (Lit 7))").unwrap();
    }
    let tree = dir.join("src").to_string_lossy().into_owned();
    let o = alang(&["export", "--codebase", &db, &tree]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(dir.join("src/docs/terms/eval.md").is_file());
    assert!(dir.join("src/docs/types/Expr.md").is_file());
    let db2 = dir.join("new.db").to_string_lossy().into_owned();
    let o = alang(&["import", "--codebase", &db2, &tree]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let a = alang_store::Codebase::open(&db).unwrap();
    let b = alang_store::Codebase::open(&db2).unwrap();
    assert_eq!(a.all_notes().unwrap(), b.all_notes().unwrap());
    assert_eq!(b.notes("eval").unwrap()[0].id, 2);
    assert!(
        b.notes("program").unwrap()[0].stale,
        "staleness survives the round trip"
    );
    let tree2 = dir.join("src2").to_string_lossy().into_owned();
    assert_eq!(
        alang(&["export", "--codebase", &db2, &tree2]).status.code(),
        Some(0)
    );
    let eval_md = std::fs::read_to_string(dir.join("src/docs/terms/eval.md")).unwrap();
    assert!(eval_md.contains("\\## #9 not a header"), "{eval_md}");
    let files = |root: PathBuf| {
        let mut out = Vec::new();
        let mut stack = vec![root.clone()];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).unwrap().filter_map(Result::ok) {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else {
                    let rel = p.strip_prefix(&root).unwrap().to_path_buf();
                    out.push((rel, std::fs::read(&p).unwrap()));
                }
            }
        }
        out.sort();
        out
    };
    let (d1, d2) = (files(dir.join("src/docs")), files(dir.join("src2/docs")));
    assert!(d1.len() >= 3, "{d1:?}");
    assert_eq!(d1, d2);
}

#[test]
fn specs_and_laws_survive_export_and_import() {
    let tmp = temp_dir("spec-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, SPEC_PROGRAM).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let tree = tree.to_str().unwrap();
    let o = alang(&["export", "--codebase", db, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    // A second export over the first must also work.
    let o = alang(&["export", "--codebase", db, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(dir.join("tree/specs/rev.al").is_file());
    assert!(dir.join("tree/laws/append-nil.al").is_file());
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["check", "--codebase", db2, "rev"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("rev/matches: failed"), "{}", stdout(&o));
    let o = alang(&["check", "--codebase", db2, "append-nil"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(stdout(&o).contains("append-nil: passed"), "{}", stdout(&o));
}

/// A `letrec` survives export and import with its hash, and its file holds the text `view`
/// prints (LR1).
#[test]
fn a_letrec_survives_export_and_import() {
    let tmp = temp_dir("letrec-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(def parity (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
         (od : (-> Int Bool) (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let o = alang(&["export", "--codebase", db, tree.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let text = std::fs::read_to_string(tree.join("terms/parity.al")).unwrap();
    let viewed = alang_store::Codebase::open(db)
        .unwrap()
        .view("parity")
        .unwrap()
        .source;
    assert_eq!(text.trim_end(), viewed, "{text}");
    assert!(text.contains("(letrec ((ev (fn (k)"), "{text}");
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(snapshot(db), snapshot(db2));
}

const REFINES_PROGRAM: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ins (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (ins x r)))))))
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (ins x (isort r))))))
(def fsort (fn (xs) (isort xs)))
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def ok? (fn (b) true))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag (isort xs))))))
(refines agree fsort isort)
(refines bagged bag-sort isort via unbag when ok?)
";

#[test]
fn refines_survive_export_and_import_with_their_hashes() {
    let tmp = temp_dir("refines-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, REFINES_PROGRAM).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["lock", "--codebase", db, "bagged"]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let tree = tree.to_str().unwrap();
    let o = alang(&["export", "--codebase", db, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    let law = std::fs::read_to_string(dir.join("tree/laws/bagged.al")).unwrap();
    assert!(
        law.contains("(refines bagged bag-sort isort via unbag when ok?)"),
        "{law}"
    );
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    // Same hashes: the lock is restored as locked, not drifted.
    let o = alang(&["locks", "--codebase", db2]);
    assert!(stdout(&o).contains("law bagged locked "), "{}", stdout(&o));
    assert!(!stdout(&o).contains("drifted"), "{}", stdout(&o));
    assert_eq!(snapshot(db), snapshot(db2));
    let o = alang(&["check", "--codebase", db2, "agree"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(stdout(&o).contains("agree: passed"), "{}", stdout(&o));
}

const NS_SPEC_PROGRAM: &str = "(namespace geo)
(def double (fn (x) (* 2 x)))
(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))
(law double-adds (fn (n) (eq (double n) (+ n n))))";

/// A namespaced spec and law are exported under `(namespace …)` headers and import back.
#[test]
fn namespaced_specs_and_laws_survive_export_and_import() {
    let tmp = temp_dir("ns-spec-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, NS_SPEC_PROGRAM).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let tree = tree.to_str().unwrap();
    let o = alang(&["export", "--codebase", db, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    for rel in ["specs/geo/double.al", "laws/geo/double-adds.al"] {
        let text = std::fs::read_to_string(dir.join("tree").join(rel)).unwrap();
        assert!(text.starts_with("(namespace geo)\n"), "{rel}: {text}");
    }
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(snapshot(db), snapshot(db2));
    let o = alang(&["check", "--codebase", db2, "geo.double"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("geo.double/even: passed"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["check", "--codebase", db2, "geo.double-adds"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("geo.double-adds: passed"),
        "{}",
        stdout(&o)
    );
}

/// A namespaced name whose last segment is a keyword (`geo.do`, Y1; `geo.handle`, V7), a user of
/// it in its namespace, and an effect's operation `fx.do`: export prints them in full where the
/// short name would be the keyword, so the tree imports back with every hash unchanged.
#[test]
fn names_ending_in_a_keyword_survive_export_and_import() {
    let tmp = temp_dir("keyword-tail-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(def geo.do 1)\n(def geo.handle 2)\n\
         (def geo.user (fn (x) (+ x (+ geo.do geo.handle))))\n\
         (effect fx.E (fx.do : (-> Int)))\n\
         (def fx.go (fn () (fx.do)))\n\
         (def fx.run (fn () (handle (fx.go) (fx.do (k) (k 1)))))\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let tree = tree.to_str().unwrap();
    let o = alang(&["export", "--codebase", db, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    for (rel, want) in [
        ("terms/geo/do.al", "(def geo.do 1)\n"),
        ("terms/geo/handle.al", "(def geo.handle 2)\n"),
        (
            "terms/geo/user.al",
            "(namespace geo)\n(def user (fn (x) (+ x (+ geo.do geo.handle))))\n",
        ),
        ("effects/fx/E.al", "(effect fx.E (fx.do : (-> Int)))\n"),
    ] {
        let text = std::fs::read_to_string(dir.join("tree").join(rel)).unwrap();
        assert_eq!(text, want, "{rel}");
    }
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(snapshot(db), snapshot(db2));
    let o = alang(&["eval", "--codebase", db2, "(+ (geo.user 1) (fx.run))"]);
    assert_eq!(stdout(&o).trim(), "5 : Int", "{}", stderr(&o));
}

/// `geo.do` is printed in full at the root, where `geo.internal.helper` can't be used: export
/// refuses it up front (`export.unprintable`) rather than write a tree that doesn't import.
#[test]
fn export_refuses_a_name_that_would_not_read_back() {
    let tmp = temp_dir("keyword-tail-internal");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(namespace geo)\n(def internal.helper (fn (x) (+ x 1)))\n\
         (def dx (fn (x) (internal.helper x)))\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let o = alang(&[
        "define",
        "--codebase",
        db.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", stderr(&o));
    // `(def geo.do …)` can't be defined in its namespace, so it is renamed in SQL (a term
    // group's bytes don't hold its name), as an image from before Y1 would hold it.
    rusqlite::Connection::open(&db)
        .unwrap()
        .execute_batch(
            "UPDATE names SET name = 'geo.do', source = replace(source, 'geo.dx', 'geo.do') \
               WHERE kind = 'term' AND name = 'geo.dx';
             UPDATE members SET display_name = 'geo.do', \
               source = replace(source, 'geo.dx', 'geo.do') WHERE display_name = 'geo.dx';",
        )
        .unwrap();
    let tree = dir.join("tree");
    let o = alang(&[
        "export",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1));
    let err = stderr(&o);
    assert!(err.contains("export.unprintable"), "{err}");
    assert!(err.contains("`geo.do` (resolve.private"), "{err}");
    assert!(!tree.exists(), "nothing is written");
}

/// A spec is checked too: `geo.do`'s is printed under its target at the root, where its
/// property can't use `geo.internal.helper`.
#[test]
fn export_refuses_a_spec_that_would_not_read_back() {
    let tmp = temp_dir("keyword-tail-spec");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(namespace geo)\n(def internal.helper (fn (x) (+ x 1)))\n(def dx (fn (x) (+ x 1)))\n\
         (spec dx : (-> Int Int) (prop p (fn (x) (eq (dx x) (internal.helper x)))))\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let o = alang(&[
        "define",
        "--codebase",
        db.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", stderr(&o));
    rusqlite::Connection::open(&db)
        .unwrap()
        .execute_batch(
            "UPDATE names SET name = replace(name, 'geo.dx', 'geo.do'), \
               source = replace(source, 'geo.dx', 'geo.do') WHERE name LIKE 'geo.dx%';
             UPDATE members SET display_name = replace(display_name, 'geo.dx', 'geo.do'), \
               source = replace(source, 'geo.dx', 'geo.do') WHERE display_name LIKE 'geo.dx%';",
        )
        .unwrap();
    let tree = dir.join("tree");
    let o = alang(&[
        "export",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1));
    let err = stderr(&o);
    assert!(err.contains("export.unprintable"), "{err}");
    assert!(
        err.contains("the spec of `geo.do` (resolve.private"),
        "{err}"
    );
    assert_eq!(
        err.matches("`geo.do` (").count(),
        1,
        "only the spec is listed; the term reads back: {err}"
    );
    assert!(!tree.exists(), "nothing is written");
}

/// Without any keyword: `app.g` uses `app.internal.h` and the root `zed`, and a later `app.zed`
/// hides that `zed`, so `app.g` is printed at the root, where `app.internal.h` can't be used.
#[test]
fn export_refuses_a_name_whose_root_reference_is_hidden() {
    let tmp = temp_dir("hidden-root-internal");
    let dir = tmp.path();
    let db = dir.join("c.db");
    for (file, text) in [
        ("r.al", "(def zed (fn (x) x))\n"),
        (
            "a.al",
            "(namespace app)\n(def internal.h (fn (x) x))\n(def g (fn (x) (internal.h (zed x))))\n",
        ),
        ("z.al", "(namespace app)\n(def zed (fn (x) x))\n"),
    ] {
        let src = dir.join(file);
        std::fs::write(&src, text).unwrap();
        let o = alang(&[
            "define",
            "--codebase",
            db.to_str().unwrap(),
            src.to_str().unwrap(),
        ]);
        assert!(o.status.success(), "{file}: {}", stderr(&o));
    }
    let tree = dir.join("tree");
    let o = alang(&[
        "export",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1));
    let err = stderr(&o);
    let d: serde_json::Value =
        serde_json::from_str(err.lines().next().unwrap()).unwrap_or_else(|e| panic!("{e}: {err}"));
    assert_eq!(d["code"], "export.unprintable", "{err}");
    assert!(
        d["message"]
            .as_str()
            .unwrap()
            .contains("`app.g` (resolve.private"),
        "{err}"
    );
    let hint = d["hint"].as_str().unwrap();
    assert_eq!(hint, alang_store::UNPRINTABLE_HINT);
    assert!(
        hint.contains("a name in its namespace hides a root name it uses")
            && hint.contains("the hiding name")
            && hint.ends_with("then try again"),
        "{hint}"
    );
    assert!(!tree.exists(), "nothing is written");
}

/// A file whose `(namespace …)` header doesn't match its path is rejected.
#[test]
fn import_rejects_a_header_that_does_not_match_the_path() {
    let tmp = temp_dir("ns-mismatch");
    let dir = tmp.path();
    let tree = dir.join("tree");
    std::fs::create_dir_all(tree.join("terms/geo")).unwrap();
    std::fs::write(tree.join(".alang-export"), "alang-export 2\n").unwrap();
    std::fs::write(
        tree.join("terms/geo/area.al"),
        "(namespace other)\n(def area 1)\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let o = alang(&[
        "import",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert!(
        stderr(&o).contains("import.name_mismatch"),
        "{}",
        stderr(&o)
    );
    assert!(!db.exists());
}

/// Writes an export tree under `dir/tree` holding `files` (path, text), and imports it into
/// `dir/c.db`.
fn import_files(dir: &Path, files: &[(&str, &str)]) -> (Output, PathBuf) {
    let tree = dir.join("tree");
    for (rel, text) in files {
        let p = tree.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    std::fs::write(tree.join(".alang-export"), "alang-export 2\n").unwrap();
    let db = dir.join("c.db");
    let o = alang(&[
        "import",
        "--codebase",
        db.to_str().unwrap(),
        tree.to_str().unwrap(),
    ]);
    (o, db)
}

/// A bad directive's error names the file it is in.
#[test]
fn import_names_the_file_of_a_bad_directive() {
    let tmp = temp_dir("ns-bad-use");
    let dir = tmp.path();
    let (o, db) = import_files(
        dir,
        &[
            ("terms/a/f.al", "(namespace a)\n(use nope)\n(def f 1)\n"),
            ("terms/g.al", "(def g 2)\n"),
        ],
    );
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert!(
        stderr(&o).contains("resolve.unknown_namespace"),
        "{}",
        stderr(&o)
    );
    assert!(
        stderr(&o).contains("\"path\":\"terms/a/f.al\""),
        "{}",
        stderr(&o)
    );
    assert!(!db.exists());
}

/// A file printed at the root (full names, no header) imports, as export's fallback writes it.
#[test]
fn import_accepts_a_root_fallback_file() {
    let tmp = temp_dir("ns-root-fallback");
    let dir = tmp.path();
    let (o, db) = import_files(dir, &[("terms/app/f.al", "(def app.f (fn (x) x))\n")]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(snapshot(db.to_str().unwrap())[0].0, "app.f");
}

/// Notes on a namespaced name survive export and import.
#[test]
fn notes_on_a_namespaced_name_survive_export_and_import() {
    let tmp = temp_dir("ns-notes");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, "(namespace geo)\n(def area (fn (r) (* r r)))\n").unwrap();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let text = dir.join("n.md");
    std::fs::write(&text, "the area of a square\n").unwrap();
    let o = alang(&[
        "note",
        "add",
        "--codebase",
        &db,
        "geo.area",
        text.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let tree = dir.join("tree").to_string_lossy().into_owned();
    let o = alang(&["export", "--codebase", &db, &tree]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let db2 = dir.join("c2.db").to_string_lossy().into_owned();
    let o = alang(&["import", "--codebase", &db2, &tree]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["notes", "--codebase", &db2, "geo.area"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("\nthe area of a square\n"),
        "{}",
        stdout(&o)
    );
    assert!(!stdout(&o).starts_with("geo.area"), "{}", stdout(&o));
    // A unique short name resolves; the full name comes first.
    let o = alang(&["notes", "--codebase", &db2, "area"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).starts_with("geo.area\n"), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("\nthe area of a square\n"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn import_rejects_an_orphan_note_and_leaves_nothing() {
    let (tmp, db) = gadt_codebase("import-orphan");
    let dir = tmp.path();
    let tree = dir.join("src").to_string_lossy().into_owned();
    assert_eq!(
        alang(&["export", "--codebase", &db, &tree]).status.code(),
        Some(0)
    );
    let hash = "a".repeat(64);
    std::fs::create_dir_all(dir.join("src/docs/terms")).unwrap();
    std::fs::write(
        dir.join("src/docs/terms/gone.md"),
        format!("## #1 2026-11-24T10:15:00Z @{hash}.0\nx\n"),
    )
    .unwrap();
    let db2 = dir.join("new.db");
    let o = alang(&["import", "--codebase", db2.to_str().unwrap(), &tree]);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert!(stderr(&o).contains("import.orphan_note"), "{}", stderr(&o));
    assert!(!db2.exists());
    let leftovers: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().contains(".tmp-"))
        .collect();
    assert!(leftovers.is_empty(), "{leftovers:?}");
}

#[test]
fn note_commands_and_find() {
    let (tmp, db) = gadt_codebase("note-cmds");
    let dir = tmp.path();
    let text = dir.join("n.md");
    std::fs::write(&text, "evaluates a typed expression\n").unwrap();
    let o = alang(&[
        "note",
        "add",
        "--codebase",
        &db,
        "eval",
        text.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "#1\n");
    let o = alang(&["notes", "--codebase", &db, "eval"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).starts_with("## #1 "), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("\nevaluates a typed expression\n"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["find", "--codebase", &db, "--docs", "typed"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("eval : "), "{}", stdout(&o));
    assert!(stdout(&o).contains("notes: #1"), "{}", stdout(&o));
    let o = alang(&["find", "--codebase", &db, "(-> (Expr a) a)"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("eval : "), "{}", stdout(&o));
    std::fs::write(&text, "edited").unwrap();
    let o = alang(&[
        "note",
        "edit",
        "--codebase",
        &db,
        "eval",
        "1",
        text.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["notes", "--codebase", &db, "eval"]);
    assert!(stdout(&o).contains("\nedited\n"), "{}", stdout(&o));
    let mut child = Command::new(ALANG)
        .args(["note", "add", "--codebase", &db, "eval", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"from stdin\n")
        .unwrap();
    let o = child.wait_with_output().unwrap();
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "#2\n");
    let o = alang(&["note", "rm", "--codebase", &db, "eval", "2"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["note", "rm", "--codebase", &db, "eval", "#1"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["note", "rm", "--codebase", &db, "eval", "1"]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("notes.unknown_id"), "{}", stderr(&o));
    let o = alang(&["note", "frob", "--codebase", &db, "eval"]);
    assert_eq!(o.status.code(), Some(2));
    let missing = dir.join("missing.db").to_string_lossy().into_owned();
    let o = alang(&["notes", "--codebase", &missing, "x"]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("cli.no_codebase"), "{}", stderr(&o));
}

const WEAK_SORT: &str = "(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))
(law sort-sorted (fn (xs) (sorted? (sort xs))))";

#[test]
fn lock_unlock_and_adequacy() {
    let tmp = temp_dir("lock");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, WEAK_SORT).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );

    let o = alang(&["lock", "--codebase", db, "sort"]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(
        stdout(&o).starts_with("locked spec sort/sorted"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["locks", "--codebase", db]);
    assert!(
        stdout(&o).starts_with("spec sort/sorted locked "),
        "{}",
        stdout(&o)
    );
    let o = alang(&["unlock", "--codebase", db, "sort"]);
    assert_eq!(stdout(&o), "unlocked sort/sorted\n");
    assert_eq!(stdout(&alang(&["locks", "--codebase", db])), "");
    for cmd in ["lock", "unlock"] {
        let o = alang(&[cmd, "--codebase", db, "insert"]);
        assert_eq!(o.status.code(), Some(1));
        assert!(
            stderr(&o).contains("`insert` has no spec, law or assumption to lock"),
            "{}",
            stderr(&o)
        );
    }

    let o = alang(&["check", "--codebase", db, "--adequacy", "sort"]);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(out.starts_with("sort: 1/2 mutants killed"), "{out}");
    // Mutants that do not type-check are normal: counted in `dropped`, with no note.
    assert!(!out.contains("note "), "{out}");
    assert!(
        out.contains("survived arm.body at sort/body/fn-body"),
        "{out}"
    );
    let o = alang(&[
        "check",
        "--codebase",
        db,
        "--adequacy",
        "--target",
        "sort",
        "sort-sorted",
    ]);
    assert!(
        stdout(&o).starts_with("sort-sorted: 1/2 mutants killed"),
        "{}",
        stdout(&o)
    );
    assert_eq!(
        alang(&["check", "--codebase", db, "--adequacy"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        alang(&["eval", "--codebase", db, "--adequacy", "1"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        alang(&["check", "--codebase", db, "--target", "sort", "sort"])
            .status
            .code(),
        Some(2)
    );
    // Locking by `name/prop`; unlocking a name with nothing locked is not an error.
    let o = alang(&["lock", "--codebase", db, "sort/sorted"]);
    assert!(
        stdout(&o).starts_with("locked spec sort/sorted"),
        "{}",
        stdout(&o)
    );
    assert!(
        alang(&["unlock", "--codebase", db, "sort/sorted"])
            .status
            .success()
    );
    let o = alang(&["unlock", "--codebase", db, "sort"]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).starts_with("nothing under"), "{}", stdout(&o));
    // A fixed seed is accepted and the output is reproducible.
    let a = alang(&[
        "check",
        "--codebase",
        db,
        "--adequacy",
        "--seed",
        "5",
        "sort",
    ]);
    let b = alang(&[
        "check",
        "--codebase",
        db,
        "--adequacy",
        "--seed",
        "5",
        "sort",
    ]);
    assert_eq!(a.status.code(), Some(1));
    assert_eq!(stdout(&a), stdout(&b));
}

#[test]
fn adequacy_out_of_time_fails_the_gate() {
    let tmp = temp_dir("adq-time");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, WEAK_SORT).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );
    // Mutants exist but none ran (the budget is spent): the gate fails.
    let o = Command::new(ALANG)
        .args(["check", "--codebase", db, "--adequacy", "sort"])
        .env("ALANG_CHECK_TIME_MS", "0")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let out = stdout(&o);
    assert!(out.contains("\nwarning adequacy.no_mutants_ran: time ran out before any mutant ran; raise the time budget ("), "{out}");
    assert!(
        out.contains(" generated: 0 dropped, of which 0 did not apply and 0 stayed in todo; "),
        "{out}"
    );
    assert!(out.contains("not run"), "{out}");
}

#[test]
fn adequacy_refuses_a_spec_that_already_fails() {
    let tmp = temp_dir("adq-fails");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(def inc (fn (x) (+ x 5)))\n(spec inc : (-> Int Int) (prop one (fn (x) (eq (inc x) (+ x 1)))))",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert_eq!(
        alang(&["check", "--codebase", db, "inc"]).status.code(),
        Some(1)
    );
    let o = alang(&["check", "--codebase", db, "--adequacy", "inc"]);
    assert_eq!(o.status.code(), Some(1), "{}{}", stdout(&o), stderr(&o));
    assert!(stderr(&o).contains("check.needs_work"), "{}", stderr(&o));
    assert!(stderr(&o).contains("inc/one"), "{}", stderr(&o));
    assert!(!stdout(&o).contains("mutants killed"), "{}", stdout(&o));
}

#[test]
fn adequacy_with_nothing_to_mutate_passes() {
    let tmp = temp_dir("adq-id");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(def id (fn (x) x))\n(spec id : (-> Int Int) (prop same (fn (x) (eq (id x) x))))",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );
    let o = alang(&["check", "--codebase", db, "--adequacy", "id"]);
    assert!(o.status.success(), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "id: no mutants to run (nothing to mutate)\n");
}

#[test]
fn check_shows_drift_after_a_helper_change() {
    let tmp = temp_dir("drift");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, WEAK_SORT).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );
    assert!(alang(&["lock", "--codebase", db, "sort"]).status.success());
    {
        let mut cb = alang_store::Codebase::open(std::path::Path::new(db)).unwrap();
        cb.update(
            "sorted?",
            "(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (< x y) (sorted? r) false)))))))",
        )
        .unwrap();
    }
    let o = alang(&["check", "--codebase", db, "sort"]);
    assert!(
        stdout(&o).contains("[drifted: re-approve with `alang lock`]"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn locks_round_trip_through_export() {
    let tmp = temp_dir("lock-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(&src, WEAK_SORT).unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    assert!(
        alang(&["define", "--codebase", db, src.to_str().unwrap()])
            .status
            .success()
    );
    for name in ["sort", "sort-sorted"] {
        assert!(alang(&["lock", "--codebase", db, name]).status.success());
    }
    let tree = dir.join("tree");
    let tree_s = tree.to_str().unwrap();
    let o = alang(&["export", "--codebase", db, tree_s]);
    assert!(o.status.success(), "{}", stderr(&o));
    let text = std::fs::read_to_string(tree.join("locks.txt")).unwrap();
    assert!(text.contains("\nlaw sort-sorted "), "{text}");
    assert!(text.starts_with("spec sort/sorted "), "{text}");
    let import = |name: &str| {
        let p = dir.join(name);
        (
            alang(&["import", "--codebase", p.to_str().unwrap(), tree_s]),
            p,
        )
    };
    let (o, db2) = import("c2.db");
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["locks", "--codebase", db2.to_str().unwrap()]);
    let shown = stdout(&o);
    assert!(shown.starts_with("spec sort/sorted locked "), "{shown}");
    assert!(shown.contains("law sort-sorted locked "), "{shown}");
    // The approved source travels with the lock.
    let tree2 = dir.join("tree2");
    let o = alang(&[
        "export",
        "--codebase",
        db2.to_str().unwrap(),
        tree2.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(
        std::fs::read_to_string(tree2.join("locks.txt")).unwrap(),
        text
    );

    // A lock approved at another member imports as drifted.
    let spec_line = text.lines().next().unwrap();
    let hash = spec_line.split(' ').nth(2).unwrap();
    let other = if hash.starts_with('0') { "1" } else { "0" };
    let moved = spec_line.replacen(hash, &format!("{other}{}", &hash[1..]), 1);
    std::fs::write(tree.join("locks.txt"), text.replacen(spec_line, &moved, 1)).unwrap();
    let (o, db4) = import("c4.db");
    assert!(o.status.success(), "{}", stderr(&o));
    let shown = stdout(&alang(&["locks", "--codebase", db4.to_str().unwrap()]));
    assert!(shown.starts_with("spec sort/sorted drifted "), "{shown}");
    assert!(shown.contains("law sort-sorted locked "), "{shown}");

    // A lock for a row the tree does not define is refused, and no codebase is left behind.
    std::fs::write(
        tree.join("locks.txt"),
        text.replace("sort-sorted", "missing"),
    )
    .unwrap();
    let (o, db3) = import("c3.db");
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("import.unknown_lock"), "{}", stderr(&o));
    assert!(!db3.exists());

    // A malformed or duplicated `locks.txt` is refused.
    for (i, bad) in ["garbage\n".to_string(), format!("{text}{text}")]
        .iter()
        .enumerate()
    {
        std::fs::write(tree.join("locks.txt"), bad).unwrap();
        let (o, p) = import(&format!("bad{i}.db"));
        assert_eq!(o.status.code(), Some(1));
        assert!(stderr(&o).contains("import.bad_locks"), "{}", stderr(&o));
        assert!(!p.exists());
    }
}

#[test]
fn a_locked_assumption_survives_export_and_import() {
    let tmp = temp_dir("assume-export");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(namespace geo)\n(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["lock", "--codebase", db, "geo.down"]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree");
    let o = alang(&["export", "--codebase", db, tree.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(
        std::fs::read_to_string(tree.join("assumptions/geo/down.al")).unwrap(),
        "(namespace geo)\n(assume-total down)\n"
    );
    let locks = std::fs::read_to_string(tree.join("locks.txt")).unwrap();
    assert!(locks.starts_with("assumption geo.down "), "{locks}");
    let db2 = dir.join("c2.db");
    let db2 = db2.to_str().unwrap();
    let o = alang(&["import", "--codebase", db2, tree.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    // The imported definition already has the assumed type.
    for line in ["(assume-total geo.down)", "geo.down : (-> Int Int)"] {
        assert!(stdout(&o).contains(line), "{}", stdout(&o));
    }
    // Same hashes: the lock is restored as locked, and the claim applies.
    let shown = stdout(&alang(&["locks", "--codebase", db2]));
    assert!(shown.starts_with("assumption geo.down locked "), "{shown}");
}

#[test]
fn check_exhaustive_shows_the_evidence() {
    let tmp = temp_dir("check-exhaustive");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(law and-commutes (fn (a b) (eq (if a b false) (if b a false))))\n\
         (law two (fn () (eq (+ 1 1) 2)))\n\
         (law small (fn (n) (< n 3)))",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["check", "--codebase", db, "and-commutes", "--exhaustive"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "and-commutes: passed (exhaustive, complete)\n");
    let o = alang(&["check", "--codebase", db, "two", "--exhaustive"]);
    assert_eq!(stdout(&o), "two: passed (example)\n");
    // Exit 1 unless every property passed, as without `--exhaustive`.
    let o = alang(&["check", "--codebase", db, "--exhaustive"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("small: failed with 3"),
        "{}",
        stdout(&o)
    );
    // Only `check` takes `--exhaustive`.
    let o = alang(&["eval", "--codebase", db, "1", "--exhaustive"]);
    assert_eq!(o.status.code(), Some(2), "{}", stderr(&o));
    // Adequacy has its own runs; `--exhaustive` does not apply to it.
    let o = alang(&[
        "check",
        "--codebase",
        db,
        "--adequacy",
        "small",
        "--exhaustive",
    ]);
    assert_eq!(o.status.code(), Some(2), "{}", stderr(&o));
}

#[test]
fn check_exhaustive_says_when_a_layer_is_too_big() {
    // Five constructors, three of them recursive: enumerating size 3 would pass the
    // enumerator's node limit, so deepening stops long before its time budget, and says so.
    let tmp = temp_dir("check-exhaustive-stopped");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(data E (N Int) (B Bool) (Add E E) (Lt E E) (If E E E))\n\
         (law e-id (fn (e) (eq (the E e) e)))",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let started = std::time::Instant::now();
    let o = alang(&["check", "--codebase", db, "e-id", "--exhaustive"]);
    status(&o, 0);
    assert!(
        stdout(&o).contains("warning check.exhaustive_stopped: stopped after size"),
        "{}",
        stdout(&o)
    );
    assert!(started.elapsed() < std::time::Duration::from_secs(20));
}

/// `alang args…` run from `dir`, so relative paths resolve against it.
fn alang_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(ALANG)
        .args(args)
        .current_dir(dir)
        .env("ALANG_CHECK_TIME_MS", "60000")
        .output()
        .unwrap()
}

/// Asserts that `o` exited with `code`, showing its output when not.
fn status(o: &Output, code: i32) {
    assert_eq!(
        o.status.code(),
        Some(code),
        "stdout: {}\nstderr: {}",
        stdout(o),
        stderr(o)
    );
}

#[test]
fn lib_pack_install_upgrade_remove() {
    // Canonical, so paths resolved from it (through a symlinked temp dir) match.
    let tmp = temp_dir("lib");
    let dir = tmp.path().canonicalize().unwrap();
    let write = |name: &str, text: &str| {
        let p = dir.join(name);
        std::fs::write(&p, text).unwrap();
        p.to_string_lossy().into_owned()
    };
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (dev, dev2, user) = (p("dev.db"), p("dev2.db"), p("user.db"));

    // Two versions of `mylib`, each packed from its own dev image. `v1` is packed from `dir`
    // by a relative path.
    let mylib1 = write(
        "mylib.al",
        "(namespace mylib)\n(def twice (fn (n) (* 2 n)))",
    );
    status(&alang(&["define", "--codebase", &dev, &mylib1]), 0);
    let o = alang_in(
        &dir,
        &[
            "lib",
            "pack",
            "--codebase",
            &dev,
            "mylib",
            "v1",
            "--version",
            "1.0.0",
        ],
    );
    status(&o, 0);
    assert_eq!(
        stdout(&o),
        format!("packed mylib (1 names) to {}\n", p("v1"))
    );
    assert!(dir.join("v1/lib.toml").is_file());
    // Packing again over the bundle is allowed; packing without a version is not.
    status(
        &alang(&[
            "lib",
            "pack",
            "--codebase",
            &dev,
            "mylib",
            &p("v1"),
            "--version",
            "1.0.0",
        ]),
        0,
    );
    let o = alang(&["lib", "pack", "--codebase", &dev, "mylib", &p("v0")]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.bad_bundle"), "{}", stderr(&o));
    let mylib2 = write(
        "mylib2.al",
        "(namespace mylib)\n(def twice (fn (n) (+ n n)))\n(def thrice (fn (n) (* 3 n)))",
    );
    status(&alang(&["define", "--codebase", &dev2, &mylib2]), 0);
    status(
        &alang(&[
            "lib",
            "pack",
            "--codebase",
            &dev2,
            "mylib",
            &p("v2"),
            "--version",
            "2.0.0",
        ]),
        0,
    );

    // `lib` commands need an existing image.
    let o = alang(&["lib", "install", "--codebase", &user, &p("v1")]);
    status(&o, 1);
    assert!(stderr(&o).contains("cli.no_codebase"), "{}", stderr(&o));
    assert!(!dir.join("user.db").exists());
    status(
        &alang(&[
            "define",
            "--codebase",
            &user,
            &write("user.al", "(def one 1)"),
        ]),
        0,
    );

    // Install v1 (by a relative path) at its default mount, and use it.
    let o = alang_in(&dir, &["lib", "install", "--codebase", &user, "v1"]);
    status(&o, 0);
    assert_eq!(stdout(&o), "lib.mylib mylib 1.0.0\n");
    let uses = write("uses.al", "(def four (lib.mylib.twice 2))");
    status(&alang(&["define", "--codebase", &user, &uses]), 0);
    let o = alang(&["eval", "--codebase", &user, "four"]);
    assert_eq!(stdout(&o), "4 : Int\n");
    // Library names are read-only.
    let edit = write("edit.al", "(namespace lib.mylib)\n(def extra 1)");
    let o = alang(&["define", "--codebase", &user, &edit]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.read_only"), "{}", stderr(&o));
    assert!(
        stderr(&o).contains(
            "install a new version (`lib_upgrade` / `alang lib upgrade`), or run \
             `alang lib unmount --codebase <file> lib.mylib --keep` to edit it in place"
        ),
        "{}",
        stderr(&o)
    );
    // A non-bundle is refused.
    let o = alang(&[
        "lib",
        "install",
        "--codebase",
        &user,
        &p("nope"),
        "--as",
        "lib.x",
    ]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.bad_bundle"), "{}", stderr(&o));

    // A dry run reports the upgrade and changes nothing.
    let o = alang(&[
        "lib",
        "upgrade",
        "--codebase",
        &user,
        "lib.mylib",
        &p("v2"),
        "--dry-run",
    ]);
    status(&o, 0);
    let report: serde_json::Value = serde_json::from_str(&stdout(&o)).unwrap();
    assert_eq!(report["changed"][0]["name"], "lib.mylib.twice", "{report}");
    assert_eq!(report["added"][0]["name"], "lib.mylib.thrice", "{report}");
    assert_eq!(report["moved"][0]["name"], "four", "{report}");
    // Its hashes are short, as the MCP tool's are; `--full-hashes` gives 64-hex (A1 T9).
    for k in ["old", "new"] {
        let h = report["moved"][0][k].as_str().unwrap();
        assert!((8..64).contains(&h.len()), "{report}");
    }
    let o = alang(&[
        "lib",
        "upgrade",
        "--codebase",
        &user,
        "lib.mylib",
        &p("v2"),
        "--dry-run",
        "--full-hashes",
    ]);
    status(&o, 0);
    let full: serde_json::Value = serde_json::from_str(&stdout(&o)).unwrap();
    for k in ["old", "new"] {
        let h = full["moved"][0][k].as_str().unwrap();
        assert!(h.len() == 64 && h.starts_with(report["moved"][0][k].as_str().unwrap()));
    }
    let o = alang(&["lib", "ls", "--codebase", &user, "--full-hashes"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("`--full-hashes` goes with `--json` or `lib upgrade`"),
        "{}",
        stderr(&o)
    );
    let ls = |want: &str| {
        let o = alang(&["lib", "ls", "--codebase", &user]);
        status(&o, 0);
        assert!(stdout(&o).starts_with(want), "{}", stdout(&o));
        stdout(&o)
    };
    ls("lib.mylib mylib 1.0.0 ");
    let o = alang(&["eval", "--codebase", &user, "(lib.mylib.thrice 1)"]);
    status(&o, 1);

    // The upgrade itself.
    let o = alang(&["lib", "upgrade", "--codebase", &user, "lib.mylib", &p("v2")]);
    status(&o, 0);
    let report: serde_json::Value = serde_json::from_str(&stdout(&o)).unwrap();
    assert_eq!(report["changed"][0]["name"], "lib.mylib.twice", "{report}");
    let out = ls("lib.mylib mylib 2.0.0 ");
    // The first line is `lib.mylib`'s; the second is the std every new image has.
    let line = out.lines().next().unwrap();
    assert!(line.ends_with(&p("v2")), "{line}");
    let o = alang(&["eval", "--codebase", &user, "(+ four (lib.mylib.thrice 1))"]);
    assert_eq!(stdout(&o), "7 : Int\n");

    // Remove: refused while `four` uses it, then forced, which puts `four` in todo.
    let o = alang(&["lib", "remove", "--codebase", &user, "lib.mylib"]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.in_use"), "{}", stderr(&o));
    let o = alang(&["lib", "remove", "--codebase", &user, "lib.mylib", "--force"]);
    status(&o, 0);
    let out = stdout(&o);
    assert!(out.starts_with("removed 2 names\n"), "{out}");
    assert!(out.contains("term four: lib.removed"), "{out}");
    let o = alang(&["lib", "ls", "--codebase", &user]);
    assert!(
        stdout(&o).starts_with("lib.std std 0.13.0 "),
        "{}",
        stdout(&o)
    );
    assert_eq!(stdout(&o).lines().count(), 1, "{}", stdout(&o));

    // Reinstalling the mount brings `twice` back: `four` checks again and leaves todo.
    let o = alang(&["lib", "install", "--codebase", &user, &p("v2")]);
    status(&o, 0);
    let out = stdout(&o);
    assert!(out.starts_with("lib.mylib mylib 2.0.0\n"), "{out}");
    assert!(out.contains("cleared term four"), "{out}");
    assert_eq!(out.lines().count(), 2, "{out}");
    let o = alang(&["eval", "--codebase", &user, "four"]);
    assert_eq!(stdout(&o), "4 : Int\n");

    // Unmount keeps a fresh install's names, as editable code.
    status(
        &alang(&[
            "lib",
            "install",
            "--codebase",
            &user,
            &p("v1"),
            "--as",
            "vendor.m",
        ]),
        0,
    );
    let o = alang(&["lib", "unmount", "--codebase", &user, "vendor.m"]);
    status(&o, 2);
    assert!(stderr(&o).contains("needs `--keep`"), "{}", stderr(&o));
    status(
        &alang(&["lib", "unmount", "--codebase", &user, "vendor.m", "--keep"]),
        0,
    );
    let edit = write("edit2.al", "(namespace vendor.m)\n(def extra (twice 5))");
    status(&alang(&["define", "--codebase", &user, &edit]), 0);
    let o = alang(&["eval", "--codebase", &user, "vendor.m.extra"]);
    assert_eq!(stdout(&o), "10 : Int\n");
    let o = alang(&["lib", "unmount", "--codebase", &user, "vendor.m", "--keep"]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.not_found"), "{}", stderr(&o));
}

#[test]
fn lib_install_builtin() {
    let tmp = temp_dir("lib-builtin");
    let dir = tmp.path().canonicalize().unwrap();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("one.al");
    std::fs::write(&src, "(def one 1)").unwrap();
    status(
        &alang(&["define", "--codebase", &db, &src.to_string_lossy()]),
        0,
    );
    // A new image already has std at `lib.std`.
    let o = alang(&["lib", "ls", "--codebase", &db]);
    status(&o, 0);
    let out = stdout(&o);
    assert!(
        out.starts_with("lib.std std 0.13.0 ") && out.ends_with(" builtin\n"),
        "{out}"
    );
    assert_eq!(out.lines().count(), 1, "{out}");
    let o = alang(&["lib", "install", "--codebase", &db, "builtin"]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.mount_taken"), "{}", stderr(&o));
    // `builtin` installs a second copy elsewhere.
    let o = alang(&[
        "lib",
        "install",
        "--codebase",
        &db,
        "builtin",
        "--as",
        "vendor.std",
    ]);
    status(&o, 0);
    assert_eq!(stdout(&o), "vendor.std std 0.13.0\n");
    let o = alang(&["eval", "--codebase", &db, "vendor.std.version"]);
    assert_eq!(stdout(&o), "\"0.13.0\" : String\n");
    // And upgrades to it change nothing.
    let o = alang(&["lib", "upgrade", "--codebase", &db, "lib.std", "builtin"]);
    status(&o, 0);
    let report: serde_json::Value = serde_json::from_str(&stdout(&o)).unwrap();
    assert_eq!(report["changed"], serde_json::json!([]), "{report}");
}

/// `alang lib upgrade lib.std builtin` takes an image with std 0.1.0 to the embedded std, and
/// its dependents move with it (N3 spec; plan Task 10).
#[test]
fn lib_upgrade_builtin_from_std_0_1_0() {
    let tmp = temp_dir("lib-upgrade-std");
    let dir = tmp.path().canonicalize().unwrap();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let old = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../alang-mcp/tests/fixtures/std-0.1.0")
        .to_string_lossy()
        .into_owned();
    let src = dir.join("banner.al");
    std::fs::write(&src, "(def banner (string-append \"v\" lib.std.version))").unwrap();
    // A new image has the embedded std; take it back to 0.1.0 first.
    status(
        &alang(&["define", "--codebase", &db, &src.to_string_lossy()]),
        0,
    );
    status(
        &alang(&["lib", "upgrade", "--codebase", &db, "lib.std", &old]),
        0,
    );
    let o = alang(&["eval", "--codebase", &db, "banner"]);
    assert_eq!(stdout(&o), "\"v0.1.0\" : String\n");
    let o = alang(&["lib", "upgrade", "--codebase", &db, "lib.std", "builtin"]);
    status(&o, 0);
    let report: serde_json::Value = serde_json::from_str(&stdout(&o)).unwrap();
    assert_eq!(report["changed"][0]["name"], "lib.std.version", "{report}");
    assert_eq!(report["moved"][0]["name"], "banner", "{report}");
    assert_eq!(report["removed"], serde_json::json!([]), "{report}");
    assert_eq!(report["todo"], serde_json::json!([]), "{report}");
    let o = alang(&["lib", "ls", "--codebase", &db]);
    assert!(
        stdout(&o).starts_with("lib.std std 0.13.0 "),
        "{}",
        stdout(&o)
    );
    let o = alang(&["eval", "--codebase", &db, "banner"]);
    assert_eq!(stdout(&o), "\"v0.13.0\" : String\n");
    let o = alang(&[
        "eval",
        "--codebase",
        &db,
        "(lib.std.list.length (Cons 1 (Cons 2 (Nil))))",
    ]);
    assert_eq!(stdout(&o), "2 : Int\n");
}

#[test]
fn lib_usage_errors_are_status_2() {
    for args in [
        &["lib", "--codebase", "x.db"][..],
        &["lib", "frob", "--codebase", "x.db"][..],
        &["lib", "install", "--codebase", "x.db"][..],
        &["lib", "install", "--codebase", "x.db", "b", "--dry-run"][..],
        &["lib", "upgrade", "--codebase", "x.db", "lib.m"][..],
        &["lib", "remove", "--codebase", "x.db", "lib.m", "--keep"][..],
        &["lib", "ls", "--codebase", "x.db", "extra"][..],
        &["lib", "pack", "--codebase", "x.db", "ns"][..],
        &[
            "lib",
            "pack",
            "--codebase",
            "x.db",
            "ns",
            "out",
            "--as",
            "m",
        ][..],
        &["lib", "install", "--codebase", "x.db", "b", "--docs"][..],
        &["define", "--codebase", "x.db", "f.al", "--force"][..],
        &["export", "--codebase", "x.db", "out", "--version", "1"][..],
        &["check", "--codebase", "x.db", "--dry-run"][..],
        &["eval", "--codebase", "x.db", "--as", "m", "1"][..],
        &["find", "--codebase", "x.db", "--name", "n", "a"][..],
        &["import", "--codebase", "x.db", "--keep", "d"][..],
    ] {
        let o = alang(args);
        assert_eq!(o.status.code(), Some(2), "args: {args:?}");
        assert!(stderr(&o).contains("usage:"), "args: {args:?}");
        assert_eq!(stdout(&o), "");
    }
}

/// Every file under `root`, by relative path, with its bytes.
fn tree_files(root: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).unwrap().filter_map(Result::ok) {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else {
                let rel = p.strip_prefix(root).unwrap().to_path_buf();
                out.push((rel, std::fs::read(&p).unwrap()));
            }
        }
    }
    out.sort();
    out
}

/// `alang lib ls` without each row's source (an import records the bundle's path there).
fn lib_rows(db: &str) -> Vec<String> {
    let o = alang(&["lib", "ls", "--codebase", db]);
    status(&o, 0);
    stdout(&o)
        .lines()
        .map(|l| l.split(' ').take(4).collect::<Vec<_>>().join(" "))
        .collect()
}

#[test]
fn export_and_import_keep_mounted_libraries() {
    let tmp = temp_dir("export-libs");
    let dir = tmp.path().canonicalize().unwrap();
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (db, db2) = (p("code.db"), p("code2.db"));
    std::fs::write(
        dir.join("app.al"),
        "(def banner (string-append \"v\" lib.std.version))",
    )
    .unwrap();
    status(&alang(&["define", "--codebase", &db, &p("app.al")]), 0);
    let o = alang(&["eval", "--codebase", &db, "banner"]);
    status(&o, 0);
    let value = stdout(&o);
    let note = dir.join("note.md");
    std::fs::write(&note, "the banner").unwrap();
    status(
        &alang(&[
            "note",
            "add",
            "--codebase",
            &db,
            "banner",
            &note.to_string_lossy(),
        ]),
        0,
    );

    let tree = dir.join("src");
    let o = alang(&["export", "--codebase", &db, &tree.to_string_lossy()]);
    status(&o, 0);
    assert!(
        stdout(&o).starts_with("exported 1 names "),
        "{}",
        stdout(&o)
    );
    assert!(tree.join("libs/lib/std/lib.toml").is_file());
    assert!(tree.join("libs/lib/std/terms/version.al").is_file());
    assert!(!tree.join("terms/lib").exists());
    assert!(tree.join("terms/banner.al").is_file());
    assert!(tree.join("docs/terms/banner.md").is_file());

    let o = alang(&["import", "--codebase", &db2, &tree.to_string_lossy()]);
    status(&o, 0);
    assert_eq!(lib_rows(&db2), lib_rows(&db));
    let o = alang(&["lib", "ls", "--codebase", &db2]);
    let shown = tree.join("libs/lib/std").display().to_string();
    assert!(stdout(&o).trim_end().ends_with(&shown), "{}", stdout(&o));
    let o = alang(&["eval", "--codebase", &db2, "banner"]);
    status(&o, 0);
    assert_eq!(stdout(&o), value);
    assert_eq!(snapshot(&db), snapshot(&db2));

    let tree2 = dir.join("src2");
    status(
        &alang(&["export", "--codebase", &db2, &tree2.to_string_lossy()]),
        0,
    );
    assert_eq!(tree_files(&tree), tree_files(&tree2));
}

/// A fresh image exports std as the embedded bundle, whose files are the multi-line pretty text,
/// and importing that tree gives every name, std's included, the same hash (PP1).
#[test]
fn std_round_trips_through_export_and_import() {
    let tmp = temp_dir("export-std");
    let dir = tmp.path().canonicalize().unwrap();
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (db, db2) = (p("code.db"), p("code2.db"));
    std::fs::write(dir.join("one.al"), "(def one 1)").unwrap();
    status(&alang(&["define", "--codebase", &db, &p("one.al")]), 0);
    let tree = dir.join("src");
    status(
        &alang(&["export", "--codebase", &db, &tree.to_string_lossy()]),
        0,
    );
    let embedded = Path::new(env!("CARGO_MANIFEST_DIR")).join("../alang-mcp/std");
    let exported = tree_files(&tree.join("libs/lib/std"));
    assert_eq!(exported, tree_files(&embedded));
    let multi = exported
        .iter()
        .filter(|(rel, bytes)| {
            rel.extension().is_some_and(|x| x == "al")
                && String::from_utf8_lossy(bytes).trim_end().lines().count() > 1
        })
        .count();
    assert!(multi > 0, "no std file wraps");
    status(
        &alang(&["import", "--codebase", &db2, &tree.to_string_lossy()]),
        0,
    );
    let (a, b) = (snapshot(&db), snapshot(&db2));
    assert!(a.iter().any(|(n, _, _)| n == "lib.std.version"), "{a:?}");
    assert_eq!(a, b);
}

#[test]
fn export_and_import_keep_a_library_at_another_mount() {
    let tmp = temp_dir("export-libs-mount");
    let dir = tmp.path().canonicalize().unwrap();
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (db, db2) = (p("code.db"), p("code2.db"));
    std::fs::write(dir.join("one.al"), "(def one 1)").unwrap();
    std::fs::write(dir.join("app.al"), "(def v vendor.std.version)").unwrap();
    status(&alang(&["define", "--codebase", &db, &p("one.al")]), 0);
    status(
        &alang(&[
            "lib",
            "install",
            "--codebase",
            &db,
            "builtin",
            "--as",
            "vendor.std",
        ]),
        0,
    );
    status(&alang(&["define", "--codebase", &db, &p("app.al")]), 0);
    let tree = dir.join("src");
    status(
        &alang(&["export", "--codebase", &db, &tree.to_string_lossy()]),
        0,
    );
    assert!(tree.join("libs/vendor/std/lib.toml").is_file());
    assert!(tree.join("libs/lib/std/lib.toml").is_file());
    assert!(!tree.join("terms/vendor").exists());
    status(
        &alang(&["import", "--codebase", &db2, &tree.to_string_lossy()]),
        0,
    );
    assert_eq!(lib_rows(&db2), lib_rows(&db));
    assert_eq!(lib_rows(&db2).len(), 2);
    let o = alang(&["eval", "--codebase", &db2, "v"]);
    assert_eq!(stdout(&o), "\"0.13.0\" : String\n");
    assert_eq!(snapshot(&db), snapshot(&db2));
    let tree2 = dir.join("src2");
    status(
        &alang(&["export", "--codebase", &db2, &tree2.to_string_lossy()]),
        0,
    );
    assert_eq!(tree_files(&tree), tree_files(&tree2));
}

#[test]
fn import_refuses_a_tampered_library_and_leaves_nothing() {
    let tmp = temp_dir("export-libs-tamper");
    let dir = tmp.path().canonicalize().unwrap();
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (db, db2) = (p("code.db"), p("code2.db"));
    std::fs::write(dir.join("one.al"), "(def one 1)").unwrap();
    status(&alang(&["define", "--codebase", &db, &p("one.al")]), 0);
    let tree = dir.join("src");
    status(
        &alang(&["export", "--codebase", &db, &tree.to_string_lossy()]),
        0,
    );
    std::fs::write(
        tree.join("libs/lib/std/terms/version.al"),
        "(def version \"9.9.9\")\n",
    )
    .unwrap();
    let o = alang(&["import", "--codebase", &db2, &tree.to_string_lossy()]);
    status(&o, 1);
    assert!(stderr(&o).contains("lib.state_mismatch"), "{}", stderr(&o));
    assert!(!Path::new(&db2).exists());
    let leftovers: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().contains(".tmp-"))
        .collect();
    assert!(leftovers.is_empty(), "{leftovers:?}");
}

#[test]
fn assumptions_lists_each_claim_with_its_state() {
    let tmp = temp_dir("assumptions");
    let dir = tmp.path();
    let src = dir.join("down.al");
    std::fs::write(
        &src,
        "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    // std's own claims (lib.std.…) are listed too; this test is about the user's.
    let own = |o: &Output| -> String {
        stdout(o)
            .lines()
            .filter(|l| !l.starts_with("lib."))
            .map(|l| format!("{l}\n"))
            .collect()
    };
    let o = alang(&["assumptions", "--codebase", db]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("lib.std.list.range\tcurrent\n"),
        "{}",
        stdout(&o)
    );
    assert_eq!(own(&o), "down\tcurrent\n");
    assert!(alang(&["lock", "--codebase", db, "down"]).status.success());
    assert_eq!(
        own(&alang(&["assumptions", "--codebase", db])),
        "down\tcurrent\tlocked\n"
    );
    assert_eq!(
        alang(&["assumptions", "--codebase", db, "extra"])
            .status
            .code(),
        Some(2)
    );
    let o = alang(&["assumptions"]);
    assert_eq!(o.status.code(), Some(2));
}

const ASSUMED: &str = "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n(assume-total down)\n\
                       (def use-down : (-> Int (! [] Int)) (fn (n) (+ 1 (down n))))\n";

#[test]
fn an_assumption_and_its_pure_user_survive_export_and_import() {
    let tmp = temp_dir("assume-roundtrip");
    let dir = tmp.path();
    let src = dir.join("a.al");
    std::fs::write(&src, ASSUMED).unwrap();
    let db = dir.join("a.db").to_str().unwrap().to_string();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = dir.join("tree").to_str().unwrap().to_string();
    let o = alang(&["export", "--codebase", &db, &tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    let db2 = dir.join("b.db").to_str().unwrap().to_string();
    let o = alang(&["import", "--codebase", &db2, &tree]);
    assert!(o.status.success(), "{}", stderr(&o));
    let c = alang_store::Codebase::open(&db2).unwrap();
    let ls = c.ls("use-down").unwrap();
    assert_eq!(ls[0].type_text, "(-> Int Int)");
    let own: Vec<String> = c
        .assumptions()
        .unwrap()
        .into_iter()
        .map(|a| a.name)
        .filter(|n| !n.starts_with("lib."))
        .collect();
    assert_eq!(own, ["down"]);
}

/// A codebase in a fresh temp dir with `defs` defined in it.
fn debug_codebase(tag: &str, defs: &str) -> (tempfile::TempDir, String) {
    let dir = temp_dir(tag);
    let src = dir.path().join("defs.al");
    std::fs::write(&src, defs).unwrap();
    let db = dir.path().join("code.db").to_string_lossy().into_owned();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    (dir, db)
}

/// `alang args…` with `input` piped to its stdin (closed after it). A command that exits
/// before reading all of it is fine. One still running after 180 s is killed and fails the
/// test.
fn alang_with_stdin(args: &[&str], input: impl AsRef<[u8]>) -> Output {
    alang_with_stdin_for(args, input.as_ref(), std::time::Duration::from_secs(180))
}

/// `alang_with_stdin`, killing the child after 120 s (the debug tests' bound) instead.
fn alang_with_stdin_within(args: &[&str], input: impl AsRef<[u8]>) -> Output {
    alang_with_stdin_for(args, input.as_ref(), std::time::Duration::from_secs(120))
}

/// `alang args…` with `input` piped to its stdin, killed (failing the test) if it still runs
/// after `limit`.
fn alang_with_stdin_for(args: &[&str], input: &[u8], limit: std::time::Duration) -> Output {
    let mut child = Command::new(ALANG)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // Write stdin on a thread too, so a child that fills its stdout before reading all of its
    // input can't block this one (and the deadline below still holds).
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    let writer = std::thread::spawn(move || match stdin.write_all(&input) {
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {}
        r => r.unwrap(),
    });
    // Read the pipes while waiting, so a full one can't block the child.
    let drain = |r: Option<Box<dyn std::io::Read + Send>>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(mut r) = r {
                let _ = r.read_to_end(&mut buf);
            }
            buf
        })
    };
    let out = drain(child.stdout.take().map(|r| Box::new(r) as _));
    let err = drain(child.stderr.take().map(|r| Box::new(r) as _));
    let deadline = std::time::Instant::now() + limit;
    let status = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break s;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("`alang {}` still ran after {limit:?}", args.join(" "));
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    writer.join().unwrap();
    Output {
        status,
        stdout: out.join().unwrap(),
        stderr: err.join().unwrap(),
    }
}

/// The `code` of each JSON diagnostic line on stderr.
fn codes(o: &Output) -> Vec<String> {
    stderr(o)
        .lines()
        .map(|l| {
            let v: serde_json::Value =
                serde_json::from_str(l).unwrap_or_else(|_| panic!("not JSON: {l}"));
            v["code"].as_str().unwrap().to_string()
        })
        .collect()
}

const DEBUG_DEFS: &str = "(def g (fn (n) (* n 2)))
(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))
(def small (fn (n) (< n 4)))
(law all_small (fn (n) (if (< n 0) true (small n))))
(def loud (fn (x) (let ((u (println \"hi\"))) (/ 10 x))))
(def bad (fn (u) (scope (fn (s) (let ((a (spawn (fn () (/ 1 0)) s))) (await a))))))
(def deep (fn (n) (if (<= n 0) (/ 1 n) (+ 1 (deep (- n 1))))))
(def spin (fn (n) (spin (+ n 1))))";

#[test]
fn debug_repl_steps_breaks_prints_and_quits() {
    let (_dir, db) = debug_codebase("debug-repl", DEBUG_DEFS);
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "b g\nc\nbt\np (+ n 1)\nc\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 0 (f 5))\n\
         breakpoint 1 at g\n\
         in g: (* n 2) (breakpoint 1)\n\
         #0 in g: (* n 2)\n    n = 6\n\
         #1 in f: (g y)\n    x = 5\n    y = 6\n\
         #2 in expr: (f 5)\n\
         => 7\n\
         => 12\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

/// Paused in a polymorphic definition, `p` types the expression at what the locals hold (D1.5).
#[test]
fn debug_repl_evaluates_at_the_paused_instance() {
    let (_dir, db) = debug_codebase("debug-instance", "(def id (fn (x) x))");
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(id 3)"],
        "b id\nc\np (+ x 1)\nc\n",
    );
    assert!(stdout(&o).contains("=> 4\n"), "{}", stdout(&o));
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

#[test]
fn debug_repl_steps_finishes_and_evaluates_in_other_frames() {
    let (_dir, db) = debug_codebase("debug-frames", DEBUG_DEFS);
    // `b -1` removes the breakpoint; `p@1` evaluates in the caller's frame; `f` reports what
    // the frame returned and where it returned to.
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "s\ns\nb g\nb small\nc\np@1 (g y)\nb -1\nf\nc\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 0 (f 5))\n\
         in expr: (f 5)\n\
         in f: (let ((y (+ x 1))) (+ 0 (g y)))\n\
         breakpoint 1 at g\n\
         breakpoint 2 at small\n\
         in g: (* n 2) (breakpoint 1)\n\
         => 12\n\
         removed breakpoint 1\n\
         returned 12\n\
         in f: (g y)\n\
         => 12\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

#[test]
fn debug_repl_reports_a_fault_with_its_backtrace() {
    let (_dir, db) = debug_codebase("debug-fault", DEBUG_DEFS);
    // The fault ends the run; its frames stay to inspect until `q`. The run faulted: status 1.
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(+ 1 (loud 0))"],
        "c\nbt\np x\ns\nq\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 1 (loud 0))\n\
         hi\n\
         error[eval.div_by_zero]: division by zero\n\
         in loud: (/ 10 x)\n\
         \x20 in expr: (loud 0)\n\
         #0 in loud: (/ 10 x)\n    x = 0\n    u = unit\n\
         #1 in expr: (loud 0)\n\
         => 0\n"
    );
    // Stepping after the final fault is an error; the REPL goes on to `q`.
    assert_eq!(codes(&o), vec!["debug.ended"]);
    status(&o, 1);
    // A fault that ends the session at once (nothing left to step) is status 1 too.
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(/ 1 0)"], "c\n");
    assert!(
        stdout(&o).contains("error[eval.div_by_zero]"),
        "{}",
        stdout(&o)
    );
    status(&o, 1);
}

#[test]
fn debug_repl_replays_a_failing_check() {
    let (_dir, db) = debug_codebase("debug-replay", DEBUG_DEFS);
    // Record the failing check explicitly (define's own check could run out of time).
    let o = alang(&["check", "--codebase", &db, "all_small"]);
    status(&o, 1);
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "--replay", "all_small"],
        "bt\np (small n)\nc\n",
    );
    assert_eq!(
        stdout(&o),
        "in all_small: (if (< n 0) true (small n))\n\
         #0 in all_small: (if (< n 0) true (small n))\n    n = 4\n\
         => false\n\
         => false\n"
    );
    status(&o, 0);
    let o = alang_with_stdin(&["debug", "--codebase", &db, "--replay", "nope"], "");
    assert_eq!(codes(&o), vec!["store.not_found"]);
    status(&o, 1);
}

#[test]
fn debug_repl_errors_let_it_continue_and_eof_ends_it() {
    let (_dir, db) = debug_codebase("debug-errors", DEBUG_DEFS);
    // A type error, an unknown command, an unknown name and a missing expression each print a
    // diagnostic; the REPL goes on. EOF (no `q`) ends the session.
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(f 1)"],
        "p (+ 1 true)\nfrob\nb nope\np\n\ns\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (f 1)\nin f: (let ((y (+ x 1))) (+ 0 (g y)))\n"
    );
    let cs = codes(&o);
    assert_eq!(cs.len(), 4, "{cs:?}");
    assert!(cs[0].starts_with("type."), "{cs:?}");
    assert_eq!(
        cs[1..],
        ["cli.debug_command", "store.not_found", "cli.debug_command"]
    );
    status(&o, 0);
    // The limits pass through; a start that does not type-check is status 1.
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "--max-steps", "5", "(f 1)"],
        "c\n",
    );
    assert!(
        stdout(&o).contains("error[eval.budget_exceeded]"),
        "{}",
        stdout(&o)
    );
    status(&o, 1);
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(+ 1 true)"], "");
    assert!(codes(&o)[0].starts_with("type."), "{}", stderr(&o));
    status(&o, 1);
}

/// `--break PATH --when EXPR` sets a conditional breakpoint before the run starts: it stops in
/// the call where the condition holds.
#[test]
fn debug_break_flags_set_conditional_breakpoints() {
    let (_dir, db) = debug_codebase("debug-break-flag", DEBUG_DEFS);
    let o = alang_with_stdin(
        &[
            "debug",
            "--codebase",
            &db,
            "--break",
            "g",
            "--when",
            "(> n 2)",
            "--break",
            "f/body",
            "(+ (g 1) (g 5))",
        ],
        "c\nbt\nbl\nq\n",
    );
    assert_eq!(
        stdout(&o),
        "breakpoint 1 at g when (> n 2)\n\
         breakpoint 2 at f/body\n\
         in expr: (+ (g 1) (g 5))\n\
         in g: (* n 2) (breakpoint 1)\n\
         #0 in g: (* n 2)\n    n = 5\n\
         #1 in expr: (g 5)\n\
         breakpoint 1 at g when (> n 2)\n\
         breakpoint 2 at f/body\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
    // A path that does not exist: the session never starts.
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "--break", "g/nope", "(g 1)"],
        "",
    );
    assert_eq!(codes(&o), ["debug.no_path"], "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
    status(&o, 1);
}

/// `w` watches a Ref: the run stops after the write that changes it, showing the old and new
/// values and the writing frame; `w -ID` removes it.
#[test]
fn debug_repl_watches_a_ref() {
    let (_dir, db) = debug_codebase(
        "debug-watch",
        "(def bump (fn (r) (ref-set! (+ (ref-get r) 1) r)))\n\
         (def run (fn (k) (let ((r (ref k)) (u (bump r)) (v (bump r))) (ref-get r))))",
    );
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(run 1)"],
        "b bump\nc\nw r\nb -1\nc\nbl\nw -1\nw -1\nc\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (run 1)\n\
         breakpoint 1 at bump\n\
         in bump: (ref-set! (+ (ref-get r) 1) r) (breakpoint 1)\n\
         watch 1 r = (ref 1)\n\
         removed breakpoint 1\n\
         watch 1 r: 1 -> 2\n\
         in bump: (ref-set! (+ (ref-get r) 1) r)\n\
         watch 1 r = (ref 2)\n\
         removed watch 1\n\
         => 3\n"
    );
    // The second `w -1`: there is no watch 1 any more.
    assert_eq!(codes(&o), ["debug.no_watch"], "{}", stderr(&o));
    status(&o, 0);
}

/// `snapshot`, then the program ends (the snapshot keeps the session open), `rewind s1` goes
/// back and the run gives the same value again.
#[test]
fn debug_repl_snapshots_and_rewinds() {
    let (_dir, db) = debug_codebase("debug-rewind", DEBUG_DEFS);
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "snapshot\nc\nrewind s1\nc\nq\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 0 (f 5))\n\
         snapshot s1 (step 0, 1 task)\n\
         => 12\n\
         snapshots: s1 (rewind NAME to go back)\n\
         rewound to s1\n\
         in expr: (+ 0 (f 5))\n\
         => 12\n\
         snapshots: s1 (rewind NAME to go back)\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

/// `fork s1 x 40` switches the REPL to a new session where `x` is 40; `q` ends both.
#[test]
fn debug_repl_forks_with_a_local_set() {
    let (_dir, db) = debug_codebase("debug-fork", DEBUG_DEFS);
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "s\ns\nsnapshot\nfork s1 x 40\nbt\nfork s1 x true\nfork\nb g\nc\np n\nq\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 0 (f 5))\n\
         in expr: (f 5)\n\
         in f: (let ((y (+ x 1))) (+ 0 (g y)))\n\
         snapshot s1 (step 3, 1 task)\n\
         session 2 (fork of 1 at s1)\n\
         set x = 40\n\
         in f: (let ((y (+ x 1))) (+ 0 (g y)))\n\
         #0 in f: (let ((y (+ x 1))) (+ 0 (g y)))\n    x = 40\n\
         #1 in expr: (f 5)\n\
         breakpoint 1 at g\n\
         in g: (* n 2) (breakpoint 1)\n\
         => 41\n"
    );
    // The fork has no snapshots of its own: `fork s1 x true` asks the fork for one; `fork`
    // alone is a usage error.
    assert_eq!(
        codes(&o),
        ["debug.no_snapshot", "cli.debug_command"],
        "{}",
        stderr(&o)
    );
    status(&o, 0);
    // `c` in the fork runs it to the end with the overridden value; the program ending (no
    // snapshots) ends the REPL. EOF after a fork ends it too.
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "s\ns\nsnapshot\nfork s1 x 40\nc\n",
    );
    assert!(stdout(&o).ends_with("=> 82\n"), "{}", stdout(&o));
    assert_eq!(stderr(&o), "");
    status(&o, 0);
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 0 (f 5))"],
        "snapshot\nfork s1\n",
    );
    assert!(
        stdout(&o).ends_with("session 2 (fork of 1 at s1)\nin expr: (+ 0 (f 5))\n"),
        "{}",
        stdout(&o)
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

/// `g` calls `f` twice: `(g 10)` is 12, and 40 once `f` doubles.
const REDEFINE_FG: &str =
    "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (let ((a (f y))) (let ((b (f a))) b))))";

/// `s` with each short hash (8 lowercase hex digits, as `redefine` and `update` print them)
/// written `H`.
fn hashes_masked(s: &str) -> String {
    let b = s.as_bytes();
    let hex = |c: u8| matches!(c, b'0'..=b'9' | b'a'..=b'f');
    let (mut out, mut i) = (String::new(), 0);
    while i < b.len() {
        let word_start = i == 0 || !b[i - 1].is_ascii_alphanumeric();
        let run = b[i..].iter().take_while(|&&c| hex(c)).count();
        if word_start && run == 8 && b.get(i + 8).is_none_or(|c| !c.is_ascii_alphanumeric()) {
            out.push('H');
            i += 8;
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

/// Writes `text` to `name` in `dir`, returning its path.
fn write_in(dir: &tempfile::TempDir, name: &str, text: &str) -> String {
    let path = dir.path().join(name);
    std::fs::write(&path, text).unwrap();
    path.to_string_lossy().into_owned()
}

/// `redefine f FILE` at a pause: new calls run the new code at once, and the breakpoint on
/// `f` moves into it (D2c B14).
#[test]
fn debug_repl_redefines_at_a_pause() {
    let (dir, db) = debug_codebase("debug-redefine", REDEFINE_FG);
    let new = write_in(&dir, "new.al", "(def f (fn (x) (* x 2)))");
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(g 10)"],
        format!("b f\nredefine f {new}\nc\nc\nc\n"),
    );
    assert_eq!(
        hashes_masked(&stdout(&o)),
        "in expr: (g 10)\n\
         breakpoint 1 at f\n\
         redefined f: #H -> #H\n  breakpoint 1 moved\n\
         in f: (* x 2) (breakpoint 1)\n\
         in f: (* x 2) (breakpoint 1)\n\
         => 40\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

/// After the program ended (its snapshot keeps the session), `redefine` applies at the next
/// rewind; redefining back to the stored code removes the redirect.
#[test]
fn debug_repl_redefines_after_the_end_and_back() {
    let (dir, db) = debug_codebase("debug-redefine-end", REDEFINE_FG);
    let new = write_in(&dir, "new.al", "(def f (fn (x) (* x 2)))");
    let old = write_in(&dir, "old.al", "(def f (fn (x) (+ x 1)))");
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(g 10)"],
        format!("snapshot\nc\nredefine f {new}\nrewind s1\nc\nredefine f {old}\nrewind s1\nc\nq\n"),
    );
    assert_eq!(
        hashes_masked(&stdout(&o)),
        "in expr: (g 10)\n\
         snapshot s1 (step 0, 1 task)\n\
         => 12\n\
         snapshots: s1 (rewind NAME to go back)\n\
         redefined f: #H -> #H\n  (applies at the next rewind)\n\
         rewound to s1\n\
         in expr: (g 10)\n\
         => 40\n\
         snapshots: s1 (rewind NAME to go back)\n\
         redefined f: back to #H\n  (applies at the next rewind)\n\
         rewound to s1\n\
         in expr: (g 10)\n\
         => 12\n\
         snapshots: s1 (rewind NAME to go back)\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
}

/// `redefine f FILE --commit` prints the update as `alang update` does and keeps the
/// session; a missing file and a definition of another type are command errors.
#[test]
fn debug_repl_redefines_and_commits() {
    let (dir, db) = debug_codebase("debug-redefine-commit", REDEFINE_FG);
    let new = write_in(&dir, "new.al", "(def f (fn (x) (* x 2)))");
    let bad = write_in(&dir, "bad.al", "(def f (fn (x) \"two\"))");
    let missing = dir.path().join("missing.al");
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(g 10)"],
        format!(
            "redefine f {}\nredefine f {bad}\nredefine f {new} --commit\nc\n",
            missing.display()
        ),
    );
    let out = hashes_masked(&stdout(&o));
    assert!(
        out.starts_with("in expr: (g 10)\nredefined f: #H -> #H\nmoved term f H -> H\n"),
        "{out}"
    );
    assert!(out.ends_with("\n=> 40\n"), "{out}");
    assert_eq!(
        codes(&o),
        ["cli.read", "debug.redefine_type"],
        "{}",
        stderr(&o)
    );
    status(&o, 0);
    let o = alang(&["eval", "--codebase", &db, "(g 10)"]);
    assert_eq!(stdout(&o), "40 : Int\n", "{}", stderr(&o));
}

/// The exit status is the last run's: a rewind or a fork replaces a final fault's 1.
#[test]
fn debug_repl_status_is_the_last_runs() {
    let (_dir, db) = debug_codebase("debug-status", DEBUG_DEFS);
    // A final fault, `rewind s1`, then `q` before the fault comes again: status 0.
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 1 (loud 0))"],
        "snapshot\nc\nrewind s1\nq\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 1 (loud 0))\n\
         snapshot s1 (step 0, 1 task)\n\
         hi\n\
         error[eval.div_by_zero]: division by zero\n\
         in loud: (/ 10 x)\n\
         \x20 in expr: (loud 0)\n\
         rewound to s1\n\
         diverged: io since s1: print\n\
         in expr: (+ 1 (loud 0))\n"
    );
    assert_eq!(stderr(&o), "");
    status(&o, 0);
    // The same with a fork that sets `x`, run to a clean end: status 0.
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 1 (loud 0))"],
        "b loud\nc\nsnapshot\nc\nfork s1 x 2\nc\n",
    );
    assert!(stdout(&o).ends_with("hi\n=> 6\n"), "{}", stdout(&o));
    assert_eq!(stderr(&o), "");
    status(&o, 0);
    // A rewind into the fault again: status 1.
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 1 (loud 0))"],
        "snapshot\nc\nrewind s1\nc\nq\n",
    );
    status(&o, 1);
}

/// `snapshots` lists them, with the io since each; `drop` drops one; rewinding past a `println`
/// says the session diverged. A finished session whose last snapshot is dropped ends the REPL.
#[test]
fn debug_repl_lists_and_drops_snapshots() {
    let (_dir, db) = debug_codebase("debug-drop", DEBUG_DEFS);
    let o = alang_with_stdin_within(
        &["debug", "--codebase", &db, "(+ 1 (loud 2))"],
        "snapshots\nsnapshot\nsnapshot mid\nc\ns\nsnapshots\ndrop mid\ndrop mid\n\
         rewind s1\nsnapshots\nrewind\nc\ndrop s1\nbt\n",
    );
    assert_eq!(
        stdout(&o),
        "in expr: (+ 1 (loud 2))\n\
         no snapshots\n\
         snapshot s1 (step 0, 1 task)\n\
         snapshot mid (step 0, 1 task)\n\
         hi\n\
         => 6\n\
         snapshots: s1, mid (rewind NAME to go back)\n\
         s1: step 0, 1 task, 1 io since\n\
         mid: step 0, 1 task, 1 io since\n\
         dropped mid\n\
         no snapshot mid\n\
         rewound to s1\n\
         diverged: io since s1: print\n\
         in expr: (+ 1 (loud 2))\n\
         s1: step 0, 1 task, 1 io since\n\
         diverged\n\
         hi\n\
         => 6\n\
         snapshots: s1 (rewind NAME to go back)\n\
         dropped s1\n\
         session 1 has ended: its program finished and it has no snapshots left\n"
    );
    // `s` after the end: the session is kept for rewinding; `rewind` without a name.
    assert_eq!(
        codes(&o),
        ["debug.ended", "cli.debug_command"],
        "{}",
        stderr(&o)
    );
    assert!(stderr(&o).contains("`rewind NAME`"), "{}", stderr(&o));
    status(&o, 0);
}

#[test]
fn debug_usage_errors_are_status_2() {
    let (_dir, db) = debug_codebase("debug-usage", DEBUG_DEFS);
    for args in [
        vec!["debug", "--codebase", &db],
        vec!["debug", "--codebase", &db, "1", "--replay", "all_small"],
        vec!["debug", "--codebase", &db, "1", "2"],
        vec!["debug", "--codebase", &db, "1", "--implementation", "f"],
        vec!["debug", "--codebase", &db, "1", "--max-steps", "x"],
        vec!["debug", "--codebase", &db, "1", "--max-steps", "0"],
        vec!["debug", "--codebase", &db, "1", "--timeout-ms", "0"],
        vec!["eval", "--codebase", &db, "1", "--max-steps", "5"],
        vec!["check", "--codebase", &db, "--replay", "all_small"],
        vec![
            "debug",
            "--codebase",
            &db,
            "--when",
            "true",
            "--break",
            "g",
            "1",
        ],
        vec![
            "debug",
            "--codebase",
            &db,
            "--break",
            "g",
            "--when",
            "true",
            "--when",
            "true",
            "1",
        ],
        vec!["debug", "--codebase", &db, "1", "--break"],
        vec!["eval", "--codebase", &db, "--break", "g", "1"],
    ] {
        let o = alang_with_stdin(&args, "");
        status(&o, 2);
    }
}

#[test]
fn debug_repl_shows_tasks_elisions_exits_and_timeouts() {
    let (_dir, db) = debug_codebase("debug-more", DEBUG_DEFS);
    // A fault in a spawned task stops there; `bt` heads each task's frames.
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(bad unit)"], "c\nbt\nc\n");
    assert_eq!(
        stdout(&o),
        "in expr: (bad unit)\n\
         error[eval.div_by_zero]: division by zero\n\
         in bad: (/ 1 0) (task 1, spawned in `bad`)\n\
         task 0:\n\
         #0 in bad: (await a)\n    s = <moved>\n    a = <task>\n\
         #1 in bad: (scope …)\n    u = unit\n\
         task 1 (spawned in `bad`):\n\
         #0 in bad: (/ 1 0)\n    _ = unit\n\
         error[eval.div_by_zero]: division by zero\n\
         in bad: (/ 1 0) (task 1, spawned in `bad`)\n"
    );
    status(&o, 1);
    // A deep stack shows its innermost and outermost frames, the rest elided.
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(deep 100)"], "c\nbt\n");
    let out = stdout(&o);
    assert!(out.contains("\n#47 in deep: "), "{out}");
    // 101 frames (the entry's call to `deep` is a tail call): 48 + 16 shown.
    assert!(out.contains("\n… 37 more frames\n#85 in deep: "), "{out}");
    assert!(
        out.ends_with("#100 in deep: (deep (- n 1))\n    n = 100\n"),
        "{out}"
    );
    status(&o, 1);
    // The program's `exit n` is shown, not passed on.
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(exit 3)"], "c\n");
    assert_eq!(stdout(&o), "in expr: (exit 3)\nexit 3\n");
    status(&o, 0);
    // `--timeout-ms` bounds the running time.
    let o = alang_with_stdin(
        &[
            "debug",
            "--codebase",
            &db,
            "--timeout-ms",
            "200",
            "--max-steps",
            "1000000000",
            "(spin 0)",
        ],
        "c\n",
    );
    assert!(stdout(&o).contains("error[eval.timeout]"), "{}", stdout(&o));
    status(&o, 1);
}

#[test]
fn debug_repl_skips_a_line_that_is_not_utf8() {
    let (_dir, db) = debug_codebase("debug-utf8", DEBUG_DEFS);
    let o = alang_with_stdin(&["debug", "--codebase", &db, "(f 1)"], b"s\xff\nc\n");
    assert_eq!(stdout(&o), "in expr: (f 1)\n=> 4\n");
    assert_eq!(codes(&o), vec!["cli.read"]);
    status(&o, 0);
}

#[test]
fn eval_takes_a_seed_and_a_real_clock() {
    let tmp = temp_dir("eval-flags");
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("z.alang");
    std::fs::write(
        &src,
        "(def z 0)
(def two (fn (u) (scope (fn (s) (let ((a (spawn (fn () (print \"a\")) s))
                                      (b (spawn (fn () (print \"b\")) s)))
                                  unit)))))",
    )
    .unwrap();
    assert_eq!(
        alang(&["define", "--codebase", &db, src.to_str().unwrap()])
            .status
            .code(),
        Some(0)
    );
    let o = alang(&["eval", "--codebase", &db, "--seed", "5", "(+ z 1)"]);
    assert_eq!(stdout(&o), "1 : Int\n", "{}", stderr(&o));
    // The seed picks the interleaving: some seed prints `ba`, and it does so every time.
    let run = |s: &str| {
        stdout(&alang(&[
            "eval",
            "--codebase",
            &db,
            "--seed",
            s,
            "(two unit)",
        ]))
    };
    let seen: std::collections::BTreeSet<String> = (0..16).map(|s| run(&s.to_string())).collect();
    assert_eq!(seen.len(), 2, "{seen:?}");
    let t = std::time::Instant::now();
    let o = alang(&["eval", "--codebase", &db, "--real-clock", "(sleep 300)"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(t.elapsed() >= std::time::Duration::from_millis(300));
    for bad in [
        &["eval", "--codebase", &db, "--seed", "x", "z"][..],
        &["eval", "--codebase", &db, "--seed", "-1", "z"],
        &["eval", "--codebase", &db, "--seed", "random", "z"],
        &["eval", "--codebase", &db, "--trials", "3", "z"],
        &["eval", "--codebase", &db, "--main", "z", "z"],
        &["todo", "--codebase", &db, "--real-clock"],
        &["check", "--codebase", &db, "--real-clock"],
        &[
            "build",
            "--codebase",
            &db,
            "--main",
            "z",
            "-o",
            "x",
            "--real-clock",
        ],
    ] {
        let o = alang(bad);
        assert_eq!(o.status.code(), Some(2), "{bad:?}: {}", stderr(&o));
    }
}

/// The CLI's runs are unrestricted (N4 plan A3): only MCP `eval` and debug sessions are held
/// to loopback. Listening on 0.0.0.0 connects nowhere.
#[test]
fn cli_eval_and_debug_reach_beyond_loopback() {
    let (_dir, db) = debug_codebase("net-open", "(def one 1)");
    let o = alang(&["eval", "--codebase", &db, "(tcp-listen \"0.0.0.0\" 0)"]);
    status(&o, 0);
    let out = stdout(&o);
    assert!(out.starts_with("(Ok <listener 0.0.0.0:"), "{out}");
    assert_eq!(stderr(&o), "");
    let o = alang_with_stdin(
        &["debug", "--codebase", &db, "(tcp-listen \"0.0.0.0\" 0)"],
        "c\n",
    );
    status(&o, 0);
    let out = stdout(&o);
    assert!(out.contains("(Ok <listener 0.0.0.0:"), "{out}");
    assert!(!stderr(&o).contains("net.not_allowed"), "{}", stderr(&o));
}

/// The CLI's runs use any path (F1 spec §7): only MCP `eval` and debug sessions are confined
/// to the image's directory.
#[test]
fn cli_eval_and_debug_read_outside_the_image_directory() {
    let (_dir, db) = debug_codebase("fs-open", "(def one 1)");
    let out = temp_dir("outside");
    let outside = out.path().join("outside.txt");
    std::fs::write(&outside, "out").unwrap();
    let expr = format!("(read-file {:?})", outside.display().to_string());
    let o = alang(&["eval", "--codebase", &db, &expr]);
    assert_eq!(
        stdout(&o),
        "(Ok \"out\") : (Result String IoError)\n",
        "{}",
        stderr(&o)
    );
    let o = alang_with_stdin(&["debug", "--codebase", &db, &expr], "c\n");
    status(&o, 0);
    assert!(stdout(&o).contains("(Ok \"out\")"), "{}", stdout(&o));
    assert!(!stderr(&o).contains("fs.not_allowed"), "{}", stderr(&o));
}

/// `serve --allow-fs` parses, as `--allow-net` does; other commands refuse it.
#[test]
fn only_serve_takes_allow_fs() {
    let tmp = temp_dir("allow-fs");
    let dir = tmp.path();
    let db = dir
        .join("missing/dir/code.db")
        .to_string_lossy()
        .into_owned();
    let o = alang(&["serve", "--allow-fs", "--codebase", &db]);
    status(&o, 1);
    assert!(!stderr(&o).contains("usage:"), "{}", stderr(&o));
    let o = alang(&["eval", "--codebase", &db, "--allow-fs", "1"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("only `serve` takes `--allow-fs`"),
        "{}",
        stderr(&o)
    );
    let help = String::from_utf8_lossy(&alang(&["--help"]).stdout).into_owned();
    assert!(help.contains("[--allow-net] [--allow-fs]"), "{help}");
    assert!(help.contains("fs.not_allowed"), "{help}");
}

/// `serve --allow-net` parses: opening a codebase that can't exist fails with diagnostics
/// (status 1) before any server starts, not with a usage error. Other commands refuse it.
#[test]
fn serve_takes_allow_net() {
    let tmp = temp_dir("allow-net");
    let dir = tmp.path();
    let db = dir
        .join("missing/dir/code.db")
        .to_string_lossy()
        .into_owned();
    let o = alang(&["serve", "--allow-net", "--codebase", &db]);
    status(&o, 1);
    assert!(!stderr(&o).contains("usage:"), "{}", stderr(&o));
    let o = alang(&["eval", "--codebase", &db, "--allow-net", "1"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("only `serve` takes `--allow-net`"),
        "{}",
        stderr(&o)
    );
    assert!(
        alang(&["--help"])
            .stdout
            .windows(11)
            .any(|w| w == b"--allow-net")
    );
}

/// Defines `src` into a fresh image (which installs std), then runs `main` natively and through
/// `alang eval`, both with `ALANG_CHECK_LEAKS=1`, and returns the native stdout after checking
/// that eval printed the same (before its `unit : Unit`) and nothing leaked. `None` without clang.
fn native_agrees_with_eval(tag: &str, src: &str) -> Option<String> {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping {tag}");
        return None;
    }
    let tmp = temp_dir(tag);
    let dir = tmp.path();
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let file = dir.join("prog.alang");
    std::fs::write(&file, src).unwrap();
    let o = alang(&["define", "--codebase", &db, file.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let out = dir.join("prog");
    let o = alang(&[
        "build",
        "--codebase",
        &db,
        "--main",
        "main",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let run = Command::new(&out)
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "stderr: {}", stderr(&run));
    assert_eq!(stderr(&run), "");
    let o = Command::new(ALANG)
        .args(["eval", "--codebase", &db, "(main unit)"])
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let native = stdout(&run);
    assert_eq!(stdout(&o), format!("{native}unit : Unit\n"));
    Some(native)
}

/// Code in todo that still holds an old version of a canonical type runs under eval with that
/// version's canonical function, and `build` refuses it (A1 T7, H-2): `main` and `h` are stale
/// after `T` changes, and the current `t-id` takes the new `T`, whose constructors are numbered
/// differently.
#[test]
fn an_old_version_of_a_type_keeps_its_canonical_function_under_eval() {
    let tmp = temp_dir("stale-canonical");
    let dir = tmp.path();
    let db = dir.join("code.db");
    {
        let mut cb = alang_store::Codebase::open(&db).unwrap();
        cb.define(
            "(def t-id (fn (t) (match t ((A n) n) (_ 0))))
(data T (canonical-via t-id) (A Int) (B))
(def h (fn (x) (Pair (show (A x)) (eq (B) (A x)))))
(def main (fn () (println (show (h 5)))))",
        )
        .unwrap();
        let u = cb
            .update("T", "(data T (canonical-via t-id) (E) (A Int))")
            .unwrap();
        assert!(u.todo.iter().any(|t| t.name == "h"), "{u:?}");
    }
    let db = db.to_string_lossy().into_owned();
    let out = dir.join("prog");
    let o = alang(&[
        "build",
        "--codebase",
        &db,
        "--main",
        "main",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_ne!(o.status.code(), Some(0));
    assert!(stderr(&o).contains("build.stale"), "{}", stderr(&o));
    let o = Command::new(ALANG)
        .args(["eval", "--codebase", &db, "(main unit)"])
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    assert_eq!(
        stdout(&o),
        "(Pair \"5\" false)\nunit : Unit\n",
        "{}",
        stderr(&o)
    );
}

/// A canonical map (a search tree seen through its in-order bindings, L1 A6) built in two
/// orders is one value to eq, compare and hash, natively as under eval, and shows as
/// `(f c)` (A7). Self-contained, so it does not depend on std's Map.
#[test]
fn canonical_maps_agree_natively() {
    let src = "(data (L a) (N) (C a (L a)))
(def lmap (fn (f xs) (match xs ((N) (N)) ((C x r) (C (f x) (lmap f r))))))
(def lfilter (fn (p xs) (match xs ((N) (N)) ((C x r) (if (p x) (C x (lfilter p r)) (lfilter p r))))))
(def lappend (fn (xs ys) (match xs ((N) ys) ((C x r) (C x (lappend r ys))))))
(def lrange (fn (a b) (if (>= a b) (N) (C a (lrange (+ a 1) b)))))
(data (Tree k v) (Leaf) (Node (Tree k v) k v (Tree k v)))
(def t-put (fn (k v t) (match t
  ((Leaf) (Node (Leaf) k v (Leaf)))
  ((Node l k2 v2 r) (if (< (compare k k2) 0) (Node (t-put k v l) k2 v2 r)
    (if (> (compare k k2) 0) (Node l k2 v2 (t-put k v r)) (Node l k v r)))))))
(def t-build (fn (ps t) (match ps ((N) t) ((C p r) (match p ((Pair k v) (t-build r (t-put k v t))))))))
(def t-items (fn (t acc) (match t ((Leaf) acc) ((Node l k v r) (t-items l (C (Pair k v) (t-items r acc)))))))
(def tm-from-list (fn (ps) (TMap (t-build ps (Leaf)))))
(def tm-to-list (fn (m) (match m ((TMap t) (t-items t (N))))))
(data (TMap k v) (opaque) (generate-via tm-from-list) (canonical-via tm-to-list) (TMap (Tree k v)))
(def up (fn (n) (tm-from-list (lmap (fn (k) (Pair k k)) (lrange 0 n)))))
(def odd-even (fn (n) (tm-from-list (lmap (fn (k) (Pair k k))
  (lappend (lfilter (fn (k) (eq (% k 2) 1)) (lrange 0 n)) (lfilter (fn (k) (eq (% k 2) 0)) (lrange 0 n)))))))
(def main (fn () (let ((a (println (show (lmap (fn (n) (Pair (eq (up n) (odd-even n))
    (Pair (compare (up n) (odd-even n)) (eq (hash (up n)) (hash (odd-even n)))))) (lrange 1 9)))))
  (b (println (show (up 2))))
  (c (println (show (Pair (eq (up 2) (up 3)) (compare (up 2) (up 3))))))
  (d (let ((ms (C (up 1) (C (up 2) (C (up 3) (N))))) (ns (C (odd-even 1) (C (odd-even 2) (C (odd-even 3) (N))))))
    (println (show (Pair ms (Pair (eq (hash ms) (hash ns)) (Pair (compare ms ns) (eq ms ns))))))))
  (e (println (show (Pair (nest 2) (Pair (eq (nest 3) (nest-oe 3)) (Pair (eq (hash (nest 3)) (hash (nest-oe 3)))
    (Pair (compare (nest 2) (nest 3)) (compare (nest-oe 3) (nest 2))))))))))
  unit)))
(def nest (fn (n) (tm-from-list (lmap (fn (k) (Pair k (up k))) (lrange 0 n)))))
(def nest-oe (fn (n) (tm-from-list (lmap (fn (k) (Pair k (odd-even k)))
  (lappend (lfilter (fn (k) (eq (% k 2) 1)) (lrange 0 n)) (lfilter (fn (k) (eq (% k 2) 0)) (lrange 0 n)))))))
";
    // c: unequal maps (the early return while canonical values are held); d: a list of maps
    // (each released after its own walk); e: maps of maps (a nested canonical type).
    let Some(out) = native_agrees_with_eval("canonical-maps", src) else {
        return;
    };
    let pairs = "(C (Pair true (Pair 0 true)) ".repeat(8) + "(N)" + &")".repeat(8);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines,
        [
            pairs.as_str(),
            "(tm-from-list (C (Pair 0 0) (C (Pair 1 1) (N))))",
            "(Pair false -1)",
            "(Pair (C (tm-from-list (C (Pair 0 0) (N))) (C (tm-from-list (C (Pair 0 0) (C (Pair 1 1) (N)))) \
             (C (tm-from-list (C (Pair 0 0) (C (Pair 1 1) (C (Pair 2 2) (N))))) (N)))) (Pair true (Pair 0 true)))",
            "(Pair (tm-from-list (C (Pair 0 (tm-from-list (N))) (C (Pair 1 (tm-from-list (C (Pair 0 0) (N)))) (N)))) \
             (Pair true (Pair true (Pair -1 1))))",
        ]
    );
}

/// A type that holds a function is one value per canonical id to eq, compare and hash,
/// natively as under eval, and shows as `(f c)` (Task 12b). The second and fourth lines call
/// the held function, so it survives the canonical walk.
#[test]
fn a_canonical_type_holding_a_function_agrees_natively() {
    let src = "(def cb-of (fn (n) (Cb n (fn (x) (+ x n)))))
(def cb-id (fn (c) (match c ((Cb n _) n))))
(data Cb (generate-via cb-of) (canonical-via cb-id) (Cb Int (-> Int Int)))
(def call (fn (c x) (match c ((Cb _ f) (f x)))))
(def main (fn () (let ((a (Cb 1 (fn (x) (* x 10)))) (b (cb-of 1))
  (u (println (show (Pair (eq a b) (Pair (compare a (cb-of 2)) (Pair (eq (hash a) (hash b)) (eq a (cb-of 2))))))))
  (v (println (show (Pair (call a 2) (call b 2)))))
  (w (println (show (Pair a (Pair b (cb-of 7)))))))
  (println (show (Pair (call a 3) (call b 3)))))))
";
    let Some(out) = native_agrees_with_eval("canonical-callbacks", src) else {
        return;
    };
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines,
        [
            "(Pair true (Pair -1 (Pair true false)))",
            "(Pair 20 3)",
            "(Pair (cb-of 1) (Pair (cb-of 1) (cb-of 7)))",
            "(Pair 30 4)",
        ]
    );
}

/// std's maps built in two orders are one value natively as under eval (S7: on main, n = 2, 4,
/// 6 and 8 gave `false`).
#[test]
fn std_maps_agree_natively() {
    let src = "(use std.list)
(use std.map)
(def up (fn (n) (map-from-list (map (fn (k) (Pair k k)) (range 0 n)))))
(def odd-even (fn (n) (map-from-list (map (fn (k) (Pair k k))
  (append (filter (fn (k) (eq (% k 2) 1)) (range 0 n)) (filter (fn (k) (eq (% k 2) 0)) (range 0 n)))))))
(def main (fn () (let ((a (println (show (map (fn (n) (Pair (eq (up n) (odd-even n))
    (Pair (compare (up n) (odd-even n)) (eq (hash (up n)) (hash (odd-even n)))))) (range 1 9)))))
  (b (println (show (up 2))))) unit)))
";
    let Some(out) = native_agrees_with_eval("std-maps", src) else {
        return;
    };
    let pairs = "(Cons (Pair true (Pair 0 true)) ".repeat(8) + "(Nil)" + &")".repeat(8);
    assert_eq!(
        out,
        format!("{pairs}\n(map-from-list (Cons (Pair 0 0) (Cons (Pair 1 1) (Nil))))\n")
    );
}

/// `update` replaces a definition and prints one `moved` line per dependent that moved.
#[test]
fn update_replaces_a_definition_and_reports_moves() {
    let tmp = temp_dir("update");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    std::fs::write(dir.join("a.al"), "(def k 1)\n(def use-k (fn () k))").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("a.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    std::fs::write(dir.join("k.al"), "(def k 2)").unwrap();
    let o = alang(&[
        "update",
        "--codebase",
        &db,
        "k",
        dir.join("k.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l.starts_with("moved term use-k ") && l.contains(" -> ")),
        "{out}"
    );
    let o = alang(&["eval", "--codebase", &db, "(use-k)"]);
    assert_eq!(stdout(&o), "2 : Int\n");
}

/// `update NAME -` reads the new form from stdin; a spec's new property is checked.
#[test]
fn update_reads_stdin_and_updates_a_spec() {
    let tmp = temp_dir("update-stdin");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    std::fs::write(
        dir.join("f.al"),
        "(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))\n(def f (fn (x) x))",
    )
    .unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("f.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang_with_stdin(
        &["update", "--codebase", &db, "f", "-"],
        "(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))) (prop q (fn () (eq (f 0) 0))))",
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(out.lines().any(|l| l == "f/q: passed (example)"), "{out}");
}

/// `update --json` prints the MCP tool's reply as one line.
#[test]
fn update_json_has_the_mcp_fields() {
    let tmp = temp_dir("update-json");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    std::fs::write(dir.join("a.al"), "(def k 1)\n(def use-k (fn () k))").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("a.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    std::fs::write(dir.join("k.al"), "(def k 2)").unwrap();
    let o = alang(&[
        "update",
        "--json",
        "--codebase",
        &db,
        "k",
        dir.join("k.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert_eq!(out.lines().count(), 1, "{out}");
    let v: serde_json::Value = serde_json::from_str(out.trim()).unwrap();
    let mut keys: Vec<&str> = v.as_object().unwrap().keys().map(|k| k.as_str()).collect();
    keys.sort();
    assert_eq!(keys, ["checks", "moved", "todo"], "{out}");
    assert!(
        v["moved"]
            .as_array()
            .unwrap()
            .iter()
            .any(|m| m["name"] == "use-k"),
        "{out}"
    );
}

/// `update` of a name that does not exist is a diagnostic (status 1), with nothing on stdout.
#[test]
fn update_of_a_missing_name_exits_1_with_a_diagnostic() {
    let tmp = temp_dir("update-missing");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    std::fs::write(dir.join("a.al"), "(def k 1)").unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("a.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    std::fs::write(dir.join("nope.al"), "(def nope 2)").unwrap();
    let o = alang(&[
        "update",
        "--codebase",
        &db,
        "nope",
        dir.join("nope.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
    assert_eq!(codes(&o), ["store.not_found"], "{}", stderr(&o));
}

/// `define -` reads stdin; `--json` prints the MCP tool's reply.
#[test]
fn define_takes_stdin_and_json() {
    let tmp = temp_dir("define-stdin");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let o = alang_with_stdin(&["define", "--codebase", &db, "-"], "(def k 1)");
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "k : Int\n");
    let o = alang_with_stdin(&["define", "--json", "--codebase", &db, "-"], "(def j 1)");
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert_eq!(out.lines().count(), 1, "{out}");
    let v: serde_json::Value = serde_json::from_str(out.trim()).unwrap();
    assert_eq!(v["items"][0]["name"], "j", "{out}");
    assert!(v["checks"].is_array(), "{out}");
}

/// `--json`, `--namespace` and `--include-libs` are refused by commands that don't take them.
#[test]
fn json_namespace_and_include_libs_are_refused_elsewhere() {
    let o = alang(&["eval", "--json", "--codebase", "x.db", "1"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains(
            "only `define`, `update`, `fill`, `patch`, `view`, `ls`, `find`, `typeof` and `context` take `--json`"
        ),
        "{}",
        stderr(&o)
    );
    let o = alang(&["check", "--json", "--codebase", "x.db"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains(
            "only `define`, `update`, `fill`, `patch`, `view`, `ls`, `find`, `typeof` and `context` take `--json`"
        ),
        "{}",
        stderr(&o)
    );
    for (cmd, flag) in [
        (
            &["define", "--codebase", "x.db", "f.al"][..],
            &["--namespace", "geo"][..],
        ),
        (
            &["define", "--codebase", "x.db", "f.al"][..],
            &["--include-libs"][..],
        ),
        (
            &["view", "--codebase", "x.db", "x"][..],
            &["--include-libs"][..],
        ),
        (
            &["typeof", "--codebase", "x.db", "1"][..],
            &["--namespace", "geo"][..],
        ),
    ] {
        let mut args = cmd.to_vec();
        args.extend(flag);
        let o = alang(&args);
        status(&o, 2);
        assert!(
            stderr(&o).contains("only `ls` and `find` take `--namespace` and `--include-libs`"),
            "{}",
            stderr(&o)
        );
    }
}

/// `update NAME -` on a missing codebase fails with `cli.no_codebase` before reading stdin.
#[test]
fn update_on_a_missing_codebase_does_not_wait_on_stdin() {
    let tmp = temp_dir("update-no-codebase");
    let dir = tmp.path();
    let db = dir.join("missing.db").to_string_lossy().into_owned();
    // stdin stays open (held in `_stdin`) until the child exits, so a read would hang.
    let mut child = Command::new(ALANG)
        .args(["update", "--codebase", &db, "k", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let _stdin = child.stdin.take();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
    while child.try_wait().unwrap().is_none() {
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            panic!("`update` waited on stdin");
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let o = child.wait_with_output().unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert_eq!(codes(&o), ["cli.no_codebase"], "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
    assert!(!Path::new(&db).exists());
}

/// A codebase with `f`, its spec `f/p`, and `geo.area` defined in it.
fn spec_codebase(tag: &str) -> (tempfile::TempDir, String) {
    let dir = temp_dir(tag);
    let db = dir.path().join("c.db").to_string_lossy().into_owned();
    std::fs::write(
        dir.path().join("f.al"),
        "(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))\n(def f (fn (x) x))",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("geo.al"),
        "(namespace geo)\n(def area (fn (w h) (* w h)))",
    )
    .unwrap();
    for f in ["f.al", "geo.al"] {
        let o = alang(&[
            "define",
            "--codebase",
            &db,
            dir.path().join(f).to_str().unwrap(),
        ]);
        assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    }
    (dir, db)
}

/// `view` of an effect shows its laws inside it, then a `conformances:` block; `view` of the
/// handler a `conforms:` block; `ls` marks the effect's laws (V8).
#[test]
fn view_shows_effect_laws_and_conformances() {
    let dir = temp_dir("view-laws");
    let db = dir.path().join("c.db").to_string_lossy().into_owned();
    std::fs::write(
        dir.path().join("store.al"),
        "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
           (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v))))))\n\
         (data (List a) (Nil) (Cons a (List a)))\n\
         (def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
         (def with-memory-store (fn (th) ((handle (th unit)\n\
           (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
           (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
           (return (x) (fn (s) x))) (Nil))))\n\
         (conforms with-memory-store Store)",
    )
    .unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.path().join("store.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["view", "--codebase", &db, "Store"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    let lines: Vec<&str> = out.lines().collect();
    let at = lines
        .iter()
        .position(|l| *l == "; conformances:")
        .expect(&out);
    assert!(
        lines[1..at].iter().any(|l| l.contains("(law put-get")),
        "{out}"
    );
    assert!(
        lines[at + 1].starts_with("; with-memory-store/put-get: passed"),
        "{out}"
    );
    let o = alang(&["view", "--codebase", &db, "with-memory-store"]);
    let out = stdout(&o);
    let lines: Vec<&str> = out.lines().collect();
    let at = lines.iter().position(|l| *l == "; conforms:").expect(&out);
    assert!(
        lines[at + 1].starts_with("; Store/put-get: passed"),
        "{out}"
    );
    let o = alang(&["ls", "--codebase", &db]);
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l.starts_with("Store/put-get : ") && l.ends_with("  [effect law]")),
        "{out}"
    );
}

/// `view` shows the header, the source, the spec and its cached checks, and the notes marker.
#[test]
fn view_shows_source_spec_and_checks() {
    let (tmp, db) = spec_codebase("view");
    let dir = tmp.path();
    let o = alang(&["view", "--codebase", &db, "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    let lines: Vec<&str> = out.lines().collect();
    assert!(
        lines[0].starts_with("; term f : (forall (a) (-> a a))  #"),
        "{out}"
    );
    assert_eq!(
        lines[0].len(),
        "; term f : (forall (a) (-> a a))  #".len() + 8,
        "{out}"
    );
    assert_eq!(lines[1], "(def f (fn (x) x))", "{out}");
    assert_eq!(
        &lines[2..4],
        [
            "; spec",
            "(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))"
        ],
        "{out}"
    );
    assert!(
        lines[4].starts_with("; f/p: passed (sampled, 100 trials, seed "),
        "{out}"
    );
    assert_eq!(lines.len(), 5, "{out}");
    std::fs::write(dir.join("n.md"), "hi\n").unwrap();
    let o = alang(&[
        "note",
        "add",
        "--codebase",
        &db,
        "f",
        dir.join("n.md").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["view", "--codebase", &db, "f"]);
    assert_eq!(
        stdout(&o).lines().last(),
        Some("; notes: 1, 2 chars (read them with `alang notes`)"),
        "{}",
        stdout(&o)
    );
    // A namespaced name shows its full name in the header and its namespace in the source.
    let o = alang(&["view", "--codebase", &db, "geo.area"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).starts_with("; term geo.area : (-> Int Int Int)  #"),
        "{}",
        stdout(&o)
    );
    assert!(stdout(&o).contains("\n(namespace geo)\n"), "{}", stdout(&o));
    // A data type shows its head.
    let (_gdir, gdb) = gadt_codebase("view-data");
    let o = alang(&["view", "--codebase", &gdb, "Expr"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).starts_with("; data (Expr a)  #"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["view", "--codebase", &gdb, "nope"]);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(stdout(&o), "");
}

#[test]
fn ls_browses_std_by_prefix() {
    let (_dir, db) = gadt_codebase("ls");
    let o = alang(&["ls", "--codebase", &db, "lib.std.map."]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines().any(|l| l.starts_with("lib.std.map.map-put : ")),
        "{out}"
    );
    assert!(
        out.lines()
            .filter(|l| !l.starts_with("(not listed"))
            .all(|l| l.contains("lib.std.map.")),
        "{out}"
    );
    // A data type's line is its head and then its options (L1), as in MCP `ls`.
    let map =
        "(lib.std.map.Map a b) (opaque) (generate-via map-from-list) (canonical-via map-to-list)";
    assert!(out.lines().any(|l| l.starts_with(map)), "{out}");
    let o = alang(&["view", "--codebase", &db, "lib.std.map.Map"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .next()
            .is_some_and(|l| l.starts_with(&format!("; data {map}  #"))),
        "{out}"
    );
    // Without a prefix, libraries stay hidden.
    let o = alang(&["ls", "--codebase", &db]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(!stdout(&o).contains("lib."), "{}", stdout(&o));
    assert!(
        stdout(&o).lines().any(|l| l.starts_with("eval : ")),
        "{}",
        stdout(&o)
    );
    let o = alang(&["ls", "--codebase", &db, "a", "b"]);
    status(&o, 2);
}

/// DX1 §4: the CLI's count line, `--kinds`, and the per-namespace summary.
#[test]
fn ls_hides_library_laws_with_a_count_line_and_kinds_lists_them() {
    let (_dir, db) = gadt_codebase("dx1-ls");
    let o = alang(&["ls", "--codebase", &db, "lib.std.list."]);
    status(&o, 0);
    let out = stdout(&o);
    let last = out.lines().last().unwrap();
    assert!(
        last.starts_with("(not listed: ") && last.ends_with(" lists them)"),
        "{out}"
    );
    assert!(last.contains("--kinds "), "{last}");
    let o = alang(&["ls", "--codebase", &db, "--kinds", "law", "lib.std.list."]);
    status(&o, 0);
    assert!(!stdout(&o).contains("(not listed"), "{}", stdout(&o));
    assert!(!stdout(&o).trim().is_empty());
    let o = alang(&["ls", "--codebase", &db, "--kinds", "spek", "lib.std.list."]);
    status(&o, 2);
    // An empty `--kinds` would list nothing: a usage error, for `ls` and `find`.
    for cmd in ["ls", "find"] {
        let o = alang(&[cmd, "--codebase", &db, "--kinds", "", "fold"]);
        status(&o, 2);
        assert!(
            stderr(&o).contains("`--kinds` needs at least one of"),
            "{}",
            stderr(&o)
        );
    }
    let o = alang(&["ls", "--codebase", &db, "--kinds", " , ", "lib.std.list."]);
    status(&o, 2);
    let o = alang(&["view", "--codebase", &db, "--kinds", "law", "f"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("only `ls` and `find` take `--kinds`"),
        "{}",
        stderr(&o)
    );
    let o = alang(&["ls", "--codebase", &db, "lib.std."]);
    status(&o, 0);
    assert!(
        stdout(&o)
            .lines()
            .any(|l| l.starts_with("lib.std.list  (") && l.ends_with(" names)")),
        "{}",
        stdout(&o)
    );
}

#[test]
fn ls_marks_checks_and_notes() {
    let (tmp, db) = spec_codebase("ls-marks");
    let dir = tmp.path();
    let o = alang(&["ls", "--codebase", &db]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l == "f/p : (-> Int Bool)  [passed (sampled, 100 trials)]"),
        "{out}"
    );
    assert!(
        out.lines().any(|l| l == "f : (forall (a) (-> a a))"),
        "{out}"
    );
    std::fs::write(dir.join("n.md"), "identity\n").unwrap();
    let o = alang(&[
        "note",
        "add",
        "--codebase",
        &db,
        "f",
        dir.join("n.md").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["ls", "--codebase", &db, "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(
        stdout(&o),
        "f : (forall (a) (-> a a))  (notes: 1)\n\
         f/p : (-> Int Bool)  [passed (sampled, 100 trials)]\n"
    );
}

/// `--namespace` narrows `ls` and `find` to one namespace.
#[test]
fn ls_and_find_take_a_namespace() {
    let (_dir, db) = spec_codebase("ls-namespace");
    let o = alang(&["ls", "--codebase", &db, "--namespace", "geo"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "geo.area : (-> Int Int Int)\n");
    let o = alang(&["find", "--codebase", &db, "a"]);
    assert!(stdout(&o).contains("geo.area : "), "{}", stdout(&o));
    let o = alang(&[
        "find",
        "--codebase",
        &db,
        "--namespace",
        "geo",
        "(-> Int Int Int)",
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "geo.area : (-> Int Int Int)\n");
    let o = alang(&["find", "--codebase", &db, "--namespace", "nowhere", "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
}

#[test]
fn typeof_prints_the_type() {
    let (_dir, db) = gadt_codebase("typeof");
    let o = alang(&["typeof", "--codebase", &db, "(fn (x) x)"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "(forall (a) (-> a a))\n");
    let o = alang(&["typeof", "--codebase", &db, "(+ 1 true)"]);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(stdout(&o), "");
    assert!(stderr(&o).contains("type.mismatch"), "{}", stderr(&o));
}

#[test]
fn find_by_name_from_the_cli() {
    let (_dir, db) = gadt_codebase("findname");
    let o = alang(&["find", "--codebase", &db, "ev"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).lines().any(|l| l.starts_with("eval : ")),
        "{}",
        stdout(&o)
    );
    assert!(!stdout(&o).contains("lib."), "{}", stdout(&o));
    let o = alang(&["find", "--codebase", &db, "--include-libs", "map-put"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("lib.std.map.map-put : "),
        "{}",
        stdout(&o)
    );
}

/// DX1 §3: matching builtins follow the items as `NAME : TYPE  (builtin)`.
#[test]
fn find_prints_matching_builtins() {
    let (_dir, db) = gadt_codebase("findbuiltin");
    let o = alang(&["find", "--codebase", &db, "catch"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l.starts_with("catch-fault : (forall") && l.ends_with("  (builtin)")),
        "{out}"
    );
}

/// `--json` prints exactly what the MCP tool replies for the same image.
#[test]
fn json_output_equals_the_mcp_result() {
    use serde_json::{Value, json};
    let (tmp, db) = spec_codebase("json-mcp");
    let dir = tmp.path();
    // A law, and a lock on `f`'s spec, so `view` shows checks and locks; and a definition
    // with holes, so `view` shows their reports (TH1).
    std::fs::write(
        dir.join("law.al"),
        "(law f-id (fn (x) (eq (f x) x)))\n(def holed (fn (x) (+ x (* ? ?y))))",
    )
    .unwrap();
    let o = alang(&[
        "define",
        "--codebase",
        &db,
        dir.join("law.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["lock", "--codebase", &db, "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang(&["view", "--json", "--codebase", &db, "f"]);
    let v: serde_json::Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    assert_eq!(v["spec"]["locks"][0]["state"], "locked", "{v}");
    let runs: [(&[&str], &str, Value); 10] = [
        (&["view", "f"], "view", json!({ "name": "f" })),
        (&["view", "holed"], "view", json!({ "name": "holed" })),
        (&["view", "f-id"], "view", json!({ "name": "f-id" })),
        (&["view", "f/p"], "view", json!({ "name": "f/p" })),
        (&["ls"], "ls", json!({})),
        (
            &["ls", "lib.std.map."],
            "ls",
            json!({ "prefix": "lib.std.map." }),
        ),
        (
            &["ls", "--namespace", "geo"],
            "ls",
            json!({ "namespace": "geo" }),
        ),
        (&["find", "a"], "find", json!({ "pattern": "a" })),
        (
            &["find", "--include-libs", "(-> Int Int Int)"],
            "find",
            json!({ "pattern": "(-> Int Int Int)", "include_libs": true }),
        ),
        (
            &["typeof", "(fn (x) x)"],
            "typeof",
            json!({ "expr": "(fn (x) x)" }),
        ),
    ];
    let mut cli = Vec::new();
    for (args, _, _) in &runs {
        let mut a = vec![args[0], "--json", "--codebase", &db];
        a.extend(&args[1..]);
        let o = alang(&a);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        let out = stdout(&o);
        assert_eq!(out.lines().count(), 1, "{args:?}: {out}");
        cli.push(serde_json::from_str::<Value>(out.trim()).unwrap());
    }
    // Every CLI process has exited: the image has one user again.
    let w = alang_mcp::Worker::open(PathBuf::from(&db)).unwrap();
    for ((args, tool, input), from_cli) in runs.into_iter().zip(cli) {
        let tool = tool.to_string();
        let reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, &tool, input));
        assert_eq!(reply.unwrap(), from_cli, "{args:?}");
    }
    drop(w);
    // `--full-hashes` prints what `full_hashes: true` replies: 64-hex hashes (A1 T9).
    let o = alang(&["view", "--json", "--full-hashes", "--codebase", &db, "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let full: Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    assert_eq!(
        full["item"]["hash"].as_str().map(str::len),
        Some(64),
        "{full}"
    );
    let w = alang_mcp::Worker::open(PathBuf::from(&db)).unwrap();
    let reply = w.call_blocking(|st| {
        alang_mcp::tools::dispatch(st, "view", json!({ "name": "f", "full_hashes": true }))
    });
    assert_eq!(reply.unwrap(), full);
    drop(w);
}

/// DX1: `--json` prints what the MCP tools reply for lean listings, summaries and builtins.
#[test]
fn dx1_listings_json_equal_the_mcp_result() {
    use serde_json::{Value, json};
    let (_dir, db) = gadt_codebase("dx1-json");
    let runs: Vec<(Vec<&str>, &str, Value)> = vec![
        (
            vec!["ls", "lib.std.list."],
            "ls",
            json!({ "prefix": "lib.std.list." }),
        ),
        (
            vec!["ls", "--kinds", "law,internal", "lib.std.bytes."],
            "ls",
            json!({ "prefix": "lib.std.bytes.", "kinds": ["law", "internal"] }),
        ),
        (
            vec!["ls", "lib.std."],
            "ls",
            json!({ "prefix": "lib.std." }),
        ),
        (vec!["find", "catch"], "find", json!({ "pattern": "catch" })),
        (
            vec!["find", "(-> (List a) Int)"],
            "find",
            json!({ "pattern": "(-> (List a) Int)" }),
        ),
        (
            vec!["find", "--include-libs", "(-> (List a) Int)"],
            "find",
            json!({ "pattern": "(-> (List a) Int)", "include_libs": true }),
        ),
    ];
    let mut cli = Vec::new();
    for (args, _, _) in &runs {
        let mut a = vec![args[0], "--json", "--codebase", &db];
        a.extend(&args[1..]);
        let o = alang(&a);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        cli.push(serde_json::from_str::<Value>(stdout(&o).trim()).unwrap());
    }
    let w = alang_mcp::Worker::open(PathBuf::from(&db)).unwrap();
    for ((args, tool, input), from_cli) in runs.into_iter().zip(cli) {
        let tool = tool.to_string();
        let reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, &tool, input));
        assert_eq!(reply.unwrap(), from_cli, "{args:?}");
    }
    drop(w);
}

/// `--json` prints short hashes; `--full-hashes` goes with `--json` only (A1 T9).
#[test]
fn json_hashes_are_short_unless_full_hashes() {
    let tmp = temp_dir("json-short");
    let db = tmp.path().join("c.db").to_string_lossy().into_owned();
    let o = alang_with_stdin(&["define", "--json", "--codebase", &db, "-"], "(def k 1)");
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let v: serde_json::Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    let short = v["items"][0]["hash"].as_str().unwrap().to_string();
    assert!((8..64).contains(&short.len()), "{v}");
    assert!(v["items"][0].get("index").is_none(), "{v}");
    // The short hash is a name for `view`.
    let o = alang(&["view", "--json", "--codebase", &db, &short]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let v: serde_json::Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    assert_eq!(v["item"]["name"], "k", "{v}");
    assert_eq!(v["item"]["hash"], short.as_str(), "{v}");
    let o = alang(&["view", "--full-hashes", "--codebase", &db, "k"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("`--full-hashes` goes with `--json` or `lib upgrade`"),
        "{}",
        stderr(&o)
    );
}

/// `fill --json` prints exactly what the MCP `fill` tool replies, each on its own image with
/// the same holed `f` (a mutation can't run twice on one image).
#[test]
fn fill_json_equals_the_mcp_result() {
    let tmp = temp_dir("fill-json");
    let dir = tmp.path();
    std::fs::write(dir.join("f.al"), "(def f : (-> Int Int) (fn (x) (+ x ?)))").unwrap();
    std::fs::write(dir.join("x.al"), "x").unwrap();
    let dbs: Vec<String> = ["cli.db", "mcp.db"]
        .iter()
        .map(|n| dir.join(n).to_string_lossy().into_owned())
        .collect();
    for db in &dbs {
        let o = alang(&[
            "define",
            "--codebase",
            db,
            dir.join("f.al").to_str().unwrap(),
        ]);
        assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    }
    let o = alang(&[
        "fill",
        "--json",
        "--codebase",
        &dbs[0],
        "f",
        "1",
        dir.join("x.al").to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert_eq!(out.lines().count(), 1, "{out}");
    let from_cli: serde_json::Value = serde_json::from_str(out.trim()).unwrap();
    let w = alang_mcp::Worker::open(PathBuf::from(&dbs[1])).unwrap();
    let reply = w.call_blocking(|st| {
        alang_mcp::tools::dispatch(
            st,
            "fill",
            serde_json::json!({"name": "f", "hole": "1", "source": "x"}),
        )
    });
    assert_eq!(reply.unwrap(), from_cli);
    drop(w);
}

/// `define` and `view` print each hole's report; `fill` prints `update`'s lines.
#[test]
fn fill_prints_what_update_prints() {
    let tmp = temp_dir("fill-text");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let o = alang_with_stdin(
        &["define", "--codebase", &db, "-"],
        "(def f : (-> Int Int) (fn (x) (+ x ?)))",
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l.starts_with("todo term f: type.hole: `f` has 1 hole: ?1 : Int")),
        "{out}"
    );
    assert!(
        out.lines().any(|l| l.starts_with("  ?1 : Int")
            && l.contains("locals: x : Int")
            && l.contains("try: x")),
        "{out}"
    );
    let o = alang(&["view", "--codebase", &db, "f"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(out.lines().any(|l| l == "; holes:"), "{out}");
    assert!(
        out.lines()
            .any(|l| l.starts_with("; ?1 : Int") && l.contains("line 1")),
        "{out}"
    );
    let o = alang_with_stdin(&["fill", "--codebase", &db, "f", "?1", "-"], "x");
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    let first = out.lines().next().unwrap_or_default();
    assert!(first.starts_with("moved term f "), "{out}");
    assert!(!out.contains("todo "), "{out}");
    // Byte for byte what `update` prints for the same change on a twin image.
    let twin = dir.join("twin.db").to_string_lossy().into_owned();
    let o = alang_with_stdin(
        &["define", "--codebase", &twin, "-"],
        "(def f : (-> Int Int) (fn (x) (+ x ?)))",
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let o = alang_with_stdin(
        &["update", "--codebase", &twin, "f", "-"],
        "(def f : (-> Int Int) (fn (x) (+ x x)))",
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), out);
    let o = alang_with_stdin(&["fill", "--codebase", &db, "f", "1", "-"], "x");
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert_eq!(codes(&o), ["store.no_such_hole"], "{}", stderr(&o));
}

#[test]
fn adequacy_notes_mutants_stuck_in_todo() {
    let tmp = temp_dir("adq-stuck");
    let dir = tmp.path();
    let src = dir.join("prog.alang");
    std::fs::write(
        &src,
        "(def tag (fn (c n) (Pair c (+ n 1))))
(def bump (fn (x) (match (tag #\\a x) ((Pair _ m) m))))
(law bump-adds (fn (x) (eq (bump x) (+ x 1))))",
    )
    .unwrap();
    let db = dir.join("c.db");
    let db = db.to_str().unwrap();
    let o = alang(&["define", "--codebase", db, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&[
        "check",
        "--codebase",
        db,
        "--adequacy",
        "--target",
        "tag",
        "bump-adds",
    ]);
    let out = stdout(&o);
    assert!(
        out.contains(&format!(
            "\nnote adequacy.stuck_in_todo: 1 of the dropped mutants stayed in todo; hint: {}\n",
            alang_check::adequacy::STUCK_IN_TODO_HINT
        )),
        "{out}"
    );
}

/// A1 T7 (Q4): `eval` and `typeof` of code that reaches todo print `eval.stale` on stderr and
/// still exit 0; `build` refuses with `build.stale`.
#[test]
fn stale_code_warns_on_eval_and_refuses_build() {
    let tmp = temp_dir("stale");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let run = |args: &[&str]| alang(args);
    let src = |name: &str, text: &str| {
        let p = dir.join(name);
        std::fs::write(&p, text).unwrap();
        p.to_string_lossy().into_owned()
    };
    let a = src(
        "a.al",
        "(def sp (fn (c) (< c 5)))\n(def words (fn (s) (if (sp s) 0 1)))\n(def main (fn () (println (show (words 3)))))",
    );
    let o = run(&["define", "--codebase", &db, &a]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let b = src("b.al", "(def sp (fn (c) 0))");
    let o = run(&["update", "--codebase", &db, "sp", &b]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("todo term words"), "{}", stdout(&o));
    for cmd in ["eval", "typeof"] {
        let o = run(&[cmd, "--codebase", &db, "(words 3)"]);
        assert_eq!(o.status.code(), Some(0), "{cmd}: {}", stderr(&o));
        let line = stderr(&o).lines().next().unwrap_or_default().to_string();
        let d: serde_json::Value =
            serde_json::from_str(&line).unwrap_or_else(|_| panic!("{cmd}: {line}"));
        assert_eq!(d["code"], "eval.stale", "{cmd}: {line}");
    }
    let o = run(&["eval", "--codebase", &db, "(sp 1)"]);
    assert_eq!(stderr(&o), "");
    let out = dir.join("bin");
    let o = run(&[
        "build",
        "--codebase",
        &db,
        "--main",
        "main",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_ne!(o.status.code(), Some(0));
    assert!(stderr(&o).contains("build.stale"), "{}", stderr(&o));
}

/// `--dry-run --json` prints what the MCP tool replies with `dry_run: true`, and keeps nothing
/// (W1a §1, C6). Both run on one image: neither changes it.
#[test]
fn dry_run_json_equals_the_mcp_result_and_keeps_nothing() {
    use serde_json::{Value, json};
    let tmp = temp_dir("dry-run");
    let dir = tmp.path();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let file = |name: &str, text: &str| {
        let p = dir.join(name);
        std::fs::write(&p, text).unwrap();
        p.to_string_lossy().into_owned()
    };
    let all = file(
        "a.al",
        "(def k 1)\n(def use-k (fn () (+ k 1)))\n(def f : (-> Int Int) (fn (x) (+ x ?)))",
    );
    status(&alang(&["define", "--codebase", &db, &all]), 0);
    let (new, k, x) = (
        file("new.al", "(def fresh (+ k 2))"),
        file("k.al", "(def k \"s\")"),
        file("x.al", "x"),
    );
    let ls = || stdout(&alang(&["ls", "--json", "--codebase", &db]));
    let before = ls();
    let runs: Vec<(Vec<&str>, &str, Value)> = vec![
        (
            vec!["define", &new],
            "define",
            json!({"source": "(def fresh (+ k 2))", "dry_run": true}),
        ),
        (
            vec!["update", "k", &k],
            "update",
            json!({"name": "k", "source": "(def k \"s\")", "dry_run": true}),
        ),
        (
            vec!["fill", "f", "1", &x],
            "fill",
            json!({"name": "f", "hole": "1", "source": "x", "dry_run": true}),
        ),
    ];
    let mut cli = Vec::new();
    for (args, _, _) in &runs {
        let mut a = vec![args[0], "--dry-run", "--json", "--codebase", &db];
        a.extend(&args[1..]);
        let o = alang(&a);
        status(&o, 0);
        let v: Value = serde_json::from_str(stdout(&o).trim()).unwrap();
        assert_eq!(v["dry_run"], true, "{args:?}: {v}");
        cli.push(v);
    }
    assert_eq!(ls(), before);
    let w = alang_mcp::Worker::open(PathBuf::from(&db)).unwrap();
    for ((args, tool, input), from_cli) in runs.into_iter().zip(cli) {
        let tool = tool.to_string();
        let reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, &tool, input));
        assert_eq!(reply.unwrap(), from_cli, "{args:?}");
    }
    drop(w);
    assert_eq!(ls(), before);
    // The text form ends with the dry-run line.
    let o = alang(&["update", "--dry-run", "--codebase", &db, "k", &k]);
    status(&o, 0);
    assert_eq!(stdout(&o).lines().last(), Some("dry run: nothing changed"));
    // A failing dry run is the real call's diagnostic.
    let bad = file("bad.al", "(def k (+ 1 \"s\"))");
    let d = alang(&["update", "--dry-run", "--codebase", &db, "k", &bad]);
    let r = alang(&["update", "--codebase", &db, "k", &bad]);
    status(&d, 1);
    assert_eq!(stderr(&d), stderr(&r));
    assert!(!stdout(&d).contains("dry run"), "{}", stdout(&d));
}

/// `--dry-run` goes with define, update, fill, patch and `lib upgrade` only, and a dry run never
/// creates a codebase.
#[test]
fn dry_run_flag_placement_and_no_new_codebase() {
    let o = alang(&["view", "--dry-run", "--codebase", "x.db", "k"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains(
            "only `define`, `update`, `fill`, `patch` and `lib upgrade` take `--dry-run`"
        ),
        "{}",
        stderr(&o)
    );
    let tmp = temp_dir("dry-new");
    let db = tmp.path().join("c.db");
    let o = alang_with_stdin(
        &[
            "define",
            "--dry-run",
            "--codebase",
            db.to_str().unwrap(),
            "-",
        ],
        "(def k 1)",
    );
    status(&o, 1);
    assert_eq!(codes(&o), ["cli.no_codebase"], "{}", stderr(&o));
    assert!(!db.exists());
    let o = alang_with_stdin(
        &[
            "update",
            "--dry-run",
            "--codebase",
            db.to_str().unwrap(),
            "k",
            "-",
        ],
        "(def k 1)",
    );
    status(&o, 1);
    assert_eq!(codes(&o), ["cli.no_codebase"], "{}", stderr(&o));
    assert!(!db.exists());
}

/// `spec_codebase` plus `g`, a user of `f`, so `f` has a dependent and `g` a dependency.
fn context_codebase(tag: &str) -> (tempfile::TempDir, String) {
    let (dir, db) = spec_codebase(tag);
    let g = dir.path().join("g.al");
    std::fs::write(&g, "(def g (fn (x) (f x)))").unwrap();
    let o = alang(&["define", "--codebase", &db, g.to_str().unwrap()]);
    status(&o, 0);
    (dir, db)
}

/// `context --json` prints exactly what the MCP tool replies (W1a §2, C6).
#[test]
fn context_json_equals_the_mcp_result() {
    use serde_json::{Value, json};
    let (_tmp, db) = context_codebase("context-json");
    let runs: [(&[&str], Value); 5] = [
        (&["f"], json!({ "name": "f" })),
        (&["f/p"], json!({ "name": "f/p" })),
        (&["g"], json!({ "name": "g" })),
        (&["geo.area"], json!({ "name": "geo.area" })),
        (
            &["--full-hashes", "f"],
            json!({ "name": "f", "full_hashes": true }),
        ),
    ];
    let mut cli = Vec::new();
    for (args, _) in &runs {
        let mut a = vec!["context", "--json", "--codebase", &db];
        a.extend(*args);
        let o = alang(&a);
        status(&o, 0);
        let out = stdout(&o);
        assert_eq!(out.lines().count(), 1, "{args:?}: {out}");
        cli.push(serde_json::from_str::<Value>(out.trim()).unwrap());
    }
    assert_eq!(cli[0]["dependents"]["items"][0]["name"], "g", "{}", cli[0]);
    assert_eq!(cli[4]["hash"].as_str().unwrap().len(), 64, "{}", cli[4]);
    // A hash prefix as results show it, 8 hex digits of f's.
    let prefix = cli[4]["hash"].as_str().unwrap()[..8].to_string();
    let o = alang(&["context", "--json", "--codebase", &db, &prefix]);
    status(&o, 0);
    let by_prefix: Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    assert_eq!(by_prefix["name"], "f", "{by_prefix}");
    let w = alang_mcp::Worker::open(PathBuf::from(&db)).unwrap();
    for ((args, input), from_cli) in runs.into_iter().zip(cli) {
        let reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, "context", input));
        assert_eq!(reply.unwrap(), from_cli, "{args:?}");
    }
    let input = json!({ "name": prefix });
    let reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, "context", input));
    assert_eq!(reply.unwrap(), by_prefix);
    drop(w);
}

/// `context` prints lines: the head, then dependencies, dependents and the spec; a missing
/// name or codebase fails as `view` does.
#[test]
fn context_prints_lines() {
    let (tmp, db) = context_codebase("context-lines");
    let o = alang(&["context", "--codebase", &db, "f"]);
    status(&o, 0);
    let out = stdout(&o);
    let lines: Vec<&str> = out.lines().collect();
    assert!(
        lines[0].starts_with("term f : (forall (a) (-> a a))  #"),
        "{out}"
    );
    assert!(lines.contains(&"used by term g"), "{out}");
    assert!(lines.contains(&"spec: checked"), "{out}");
    assert!(lines.contains(&"  f/p: passed"), "{out}");
    let o = alang(&["context", "--codebase", &db, "g"]);
    status(&o, 0);
    let out = stdout(&o);
    assert!(out.starts_with("term g : "), "{out}");
    assert!(
        out.lines()
            .any(|l| l.starts_with("uses term f : (forall (a) (-> a a))  #")),
        "{out}"
    );
    assert!(out.lines().any(|l| l == "spec: none"), "{out}");
    let o = alang(&["context", "--codebase", &db, "nope"]);
    status(&o, 1);
    assert_eq!(codes(&o), ["store.not_found"], "{}", stderr(&o));
    let missing = tmp.path().join("none.db").to_string_lossy().into_owned();
    let o = alang(&["context", "--codebase", &missing, "f"]);
    status(&o, 1);
    assert_eq!(codes(&o), ["cli.no_codebase"], "{}", stderr(&o));
    assert!(!tmp.path().join("none.db").exists());
}

/// `alang patch --json` replies as the MCP `patch` tool does (W1b C6).
#[test]
fn patch_json_equals_the_mcp_result() {
    let dir = temp_dir("w1b-patch");
    let db = dir.path().join("c.db");
    let db = db.to_str().unwrap();
    let defs = dir.path().join("d.al");
    std::fs::write(&defs, "(def one 1)\n(def two (+ one 1))").unwrap();
    status(
        &alang(&["define", "--codebase", db, defs.to_str().unwrap()]),
        0,
    );
    let src = dir.path().join("p.al");
    std::fs::write(&src, "\"s\"").unwrap();
    let args = [
        "patch",
        "--codebase",
        db,
        "one",
        "one/body",
        src.to_str().unwrap(),
        "--dry-run",
        "--json",
    ];
    let o = alang(&args);
    status(&o, 0);
    assert_eq!(stdout(&o).lines().count(), 1, "{}", stdout(&o));
    let cli: serde_json::Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    let w = alang_mcp::Worker::open(PathBuf::from(db)).unwrap();
    let input = serde_json::json!({
        "name": "one", "path": "one/body", "source": "\"s\"", "dry_run": true
    });
    let mcp = w
        .call_blocking(move |st| alang_mcp::tools::dispatch(st, "patch", input))
        .unwrap();
    drop(w);
    assert_eq!(cli, mcp);
    assert_eq!(cli["dry_run"], true, "{cli}");
    assert_eq!(cli["todo"][0]["name"], "two", "{cli}");
    // The text form ends as every dry run does, and nothing changed.
    let mut text = args.to_vec();
    text.pop();
    let o = alang(&text);
    status(&o, 0);
    assert_eq!(
        stdout(&o).lines().last(),
        Some("dry run: nothing changed"),
        "{}",
        stdout(&o)
    );
    let o = alang(&["view", "--codebase", db, "one"]);
    status(&o, 0);
    assert!(stdout(&o).contains("(def one 1)"), "{}", stdout(&o));
}

/// `alang patch` reads stdin, refuses a stale `--at`, and only `patch` takes `--at`.
#[test]
fn patch_reads_stdin_takes_at_and_reports_errors_as_json() {
    let dir = temp_dir("w1b-patch-at");
    let db = dir.path().join("c.db");
    let db = db.to_str().unwrap();
    let defs = dir.path().join("d.al");
    std::fs::write(&defs, "(def f (fn (x) (+ x 1)))").unwrap();
    status(
        &alang(&["define", "--codebase", db, defs.to_str().unwrap()]),
        0,
    );
    let path = "f/body/fn-body/arg[1]";
    let o = alang_with_stdin_within(
        &[
            "patch",
            "--codebase",
            db,
            "f",
            path,
            "-",
            "--at",
            "00000000",
        ],
        "2",
    );
    status(&o, 1);
    assert_eq!(codes(&o), ["patch.stale"], "{}", stderr(&o));
    // Under `--json` too, the refusal is one JSON diagnostic on stderr and stdout is empty.
    let o = alang_with_stdin_within(
        &[
            "patch",
            "--json",
            "--codebase",
            db,
            "f",
            path,
            "-",
            "--at",
            "00000000",
        ],
        "2",
    );
    status(&o, 1);
    assert!(stdout(&o).is_empty(), "{}", stdout(&o));
    let err: serde_json::Value = serde_json::from_str(stderr(&o).trim()).unwrap();
    assert_eq!(err["code"], "patch.stale", "{err}");
    assert!(
        err["message"]
            .as_str()
            .unwrap()
            .contains("`f` is no longer at"),
        "{err}"
    );
    // A malformed `--at` is a usage error, not a stale one.
    let o = alang_with_stdin_within(
        &[
            "patch",
            "--codebase",
            db,
            "f",
            path,
            "-",
            "--at",
            "ABCDEF12",
        ],
        "2",
    );
    status(&o, 1);
    assert_eq!(codes(&o), ["patch.bad_at"], "{}", stderr(&o));
    let ctx = alang(&["context", "--json", "--codebase", db, "f"]);
    status(&ctx, 0);
    let ctx: serde_json::Value = serde_json::from_str(stdout(&ctx).trim()).unwrap();
    let at = ctx["hash"].as_str().unwrap().to_string();
    let o = alang_with_stdin_within(
        &["patch", "--codebase", db, "f", path, "-", "--at", &at],
        "2",
    );
    status(&o, 0);
    assert!(stdout(&o).contains("moved term f"), "{}", stdout(&o));
    let o = alang(&["view", "--codebase", db, "f"]);
    assert!(stdout(&o).contains("(+ x 2)"), "{}", stdout(&o));
    let o = alang(&["update", "--codebase", db, "f", "-", "--at", "00000000"]);
    status(&o, 2);
    assert!(
        stderr(&o).contains("only `patch` takes `--at`"),
        "{}",
        stderr(&o)
    );
    // No codebase: refused with `cli.no_codebase` (stdin closed), and none is created.
    let missing = dir.path().join("none.db");
    let o = alang(&[
        "patch",
        "--codebase",
        missing.to_str().unwrap(),
        "f",
        path,
        "-",
    ]);
    status(&o, 1);
    assert_eq!(codes(&o), ["cli.no_codebase"], "{}", stderr(&o));
    assert!(!missing.exists());
}

/// A dependent's todo `fix` reads the same from `alang update --json` as from MCP `update`, the
/// text form prints it, MCP `todo` holds it, and a failed define's stderr JSON carries an edit
/// fix (W1b T8).
#[test]
fn update_json_with_a_fix_equals_the_mcp_result_and_errors_carry_fix() {
    let dir = temp_dir("w1b-fix");
    let db = dir.path().join("c.db");
    let db = db.to_str().unwrap();
    let d = dir.path().join("d.al");
    std::fs::write(
        &d,
        "(data Shape (Circle Int) (Square Int))\n(def area (fn (s) (match s ((Circle r) r) ((Square w) w))))",
    )
    .unwrap();
    status(
        &alang(&["define", "--codebase", db, d.to_str().unwrap()]),
        0,
    );
    let new = "(data Shape (Circle Int) (Square Int) (Tri Int))";
    let u = dir.path().join("u.al");
    std::fs::write(&u, new).unwrap();
    let u = u.to_str().unwrap();
    let o = alang(&[
        "update",
        "--codebase",
        db,
        "Shape",
        u,
        "--dry-run",
        "--json",
    ]);
    status(&o, 0);
    let cli: serde_json::Value = serde_json::from_str(stdout(&o).trim()).unwrap();
    let w = alang_mcp::Worker::open(PathBuf::from(db)).unwrap();
    let input = serde_json::json!({ "name": "Shape", "source": new, "dry_run": true });
    let mcp = w
        .call_blocking(move |st| alang_mcp::tools::dispatch(st, "update", input))
        .unwrap();
    drop(w);
    assert_eq!(cli, mcp);
    let fix = &cli["todo"][0]["fix"]["patch"];
    assert_eq!(fix["name"], "area", "{cli}");
    assert_eq!(fix["path"], "area/body/fn-body", "{cli}");
    // The text form prints the fix; MCP `todo` then holds the same one.
    let o = alang(&["update", "--codebase", db, "Shape", u]);
    status(&o, 0);
    assert!(
        stdout(&o).contains("  fix: patch area/body/fn-body with "),
        "{}",
        stdout(&o)
    );
    let w = alang_mcp::Worker::open(PathBuf::from(db)).unwrap();
    let todo = w
        .call_blocking(|st| alang_mcp::tools::dispatch(st, "todo", serde_json::json!({})))
        .unwrap();
    drop(w);
    let entry = todo["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "area")
        .cloned()
        .unwrap();
    assert_eq!(entry["fix"], cli["todo"][0]["fix"], "{todo}");
    // A failed define's error JSON on stderr carries the edit fix MCP `define` gives, at the
    // misspelled name.
    let src = "(def g (fn (s) (match s ((Circel r) r) ((Square w) w) ((Tri t) t))))";
    let bad = dir.path().join("bad.al");
    std::fs::write(&bad, src).unwrap();
    let o = alang(&["define", "--codebase", db, bad.to_str().unwrap()]);
    status(&o, 1);
    let lines: Vec<serde_json::Value> = stderr(&o)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap_or_else(|_| panic!("not JSON: {l}")))
        .collect();
    assert_eq!(lines.len(), 1, "{}", stderr(&o));
    let cli_fix = lines[0]["fix"].clone();
    let w = alang_mcp::Worker::open(PathBuf::from(db)).unwrap();
    let input = serde_json::json!({ "source": src });
    let ds = w
        .call_blocking(move |st| alang_mcp::tools::dispatch(st, "define", input))
        .unwrap_err();
    drop(w);
    assert_eq!(ds.len(), 1, "{ds:#?}");
    let mcp_fix = serde_json::to_value(&ds[0]).unwrap()["fix"].clone();
    assert_eq!(cli_fix, mcp_fix);
    let e = &cli_fix["edit"];
    let off = e["offset"].as_u64().unwrap() as usize;
    let len = e["length"].as_u64().unwrap() as usize;
    assert_eq!(&src[off..off + len], "Circel", "{cli_fix}");
    assert_eq!(e["replace_with"], "Circle", "{cli_fix}");
}

/// A todo fix printed for a member after the first of its group keeps `:N`, and the printed
/// `at` is accepted by `alang patch --at`.
#[test]
fn a_printed_todo_fix_at_a_later_member_patches_with_its_at() {
    let dir = temp_dir("w1b-fix-member");
    let db = dir.path().join("c.db");
    let db = db.to_str().unwrap();
    let d = dir.path().join("d.al");
    std::fs::write(
        &d,
        "(data Shape (Circle Int) (Square Int))\n\
         (def ev (fn (n) (if (eq n 0) true (od (- n 1)))))\n\
         (def od (fn (n) (match (Circle n) ((Circle r) (ev r)) ((Square w) false))))",
    )
    .unwrap();
    status(
        &alang(&["define", "--codebase", db, d.to_str().unwrap()]),
        0,
    );
    let u = dir.path().join("u.al");
    std::fs::write(&u, "(data Shape (Circle Int) (Squares Int))").unwrap();
    let o = alang(&["update", "--codebase", db, "Shape", u.to_str().unwrap()]);
    status(&o, 0);
    let out = stdout(&o);
    let line = out
        .lines()
        .filter_map(|l| l.strip_prefix("  fix: patch "))
        .find(|l| l.ends_with(')') && l.rsplit_once("(at ").is_some_and(|(_, a)| a.contains(':')))
        .unwrap_or_else(|| panic!("no fix on a member > 0: {out}"));
    let (rest, at) = line.rsplit_once(" (at ").unwrap();
    let at = at.strip_suffix(')').unwrap();
    let (path, source) = rest.split_once(" with ").unwrap();
    let name = path.split('/').next().unwrap();
    let o = alang_with_stdin_within(
        &["patch", "--codebase", db, name, path, "-", "--at", at],
        source,
    );
    status(&o, 0);
    let o = alang(&["todo", "--codebase", db]);
    assert!(!stdout(&o).contains("unknown_ctor"), "{}", stdout(&o));
}
