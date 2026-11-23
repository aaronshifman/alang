//! End-to-end tests of the `alang` binary.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ALANG: &str = env!("CARGO_BIN_EXE_alang");

fn corpus(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../alang-interp/tests/corpus")
        .join(name)
}

/// A fresh temp dir for one test.
fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("alang-cli-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn alang(args: &[&str]) -> Output {
    Command::new(ALANG).args(args).output().unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// A codebase with acceptance A (`gadt.alang`) defined in it.
fn gadt_codebase(tag: &str) -> (PathBuf, String) {
    let dir = temp_dir(tag);
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = corpus("gadt.alang");
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    (dir, db)
}

#[test]
fn define_prints_each_item() {
    let dir = temp_dir("define");
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = corpus("gadt.alang");
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(
        stdout(&o),
        "(Expr a)\n\
         eval : (forall (t) (-> (Expr t) t))\n\
         program : (Expr Int)\n\
         main : (-> Unit Unit)\n"
    );
    // Defining the same names again is an error, reported as JSON.
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1));
    for line in stderr(&o).lines() {
        let v: serde_json::Value = serde_json::from_str(line).unwrap();
        assert!(v["code"].as_str().unwrap().starts_with("store."), "{line}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn eval_prints_value_and_type() {
    let (dir, db) = gadt_codebase("eval");
    let o = alang(&["eval", "--codebase", &db, "(eval (Add (Lit 40) (Lit 2)))"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), "42 : Int\n");
    // The program's output goes straight to stdout, before the value.
    let o = alang(&["eval", "--codebase", &db, "(main unit)"]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let want = std::fs::read_to_string(corpus("gadt.out")).unwrap();
    assert_eq!(stdout(&o), format!("{want}unit : Unit\n"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn eval_exit_sets_the_status() {
    let (dir, db) = gadt_codebase("exit");
    let o = alang(&["eval", "--codebase", &db, "(exit 7)"]);
    assert_eq!(o.status.code(), Some(7), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), "");
    let o = alang(&["eval", "--codebase", &db, "(exit 300)"]);
    assert_eq!(o.status.code(), Some(255));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_type_error_is_status_1_with_json() {
    let (dir, db) = gadt_codebase("type-error");
    let o = alang(&["eval", "--codebase", &db, "(+ 1 true)"]);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(stdout(&o), "");
    let err = stderr(&o);
    let first = err.lines().next().expect("a diagnostic line");
    let v: serde_json::Value = serde_json::from_str(first).unwrap();
    assert_eq!(v["code"], "type.mismatch");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_fault_is_status_101() {
    let (dir, db) = gadt_codebase("fault");
    let o = alang(&["eval", "--codebase", &db, "(/ 1 0)"]);
    assert_eq!(o.status.code(), Some(101));
    let v: serde_json::Value = serde_json::from_str(stderr(&o).lines().next().unwrap()).unwrap();
    assert_eq!(v["code"], "eval.div_by_zero");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn build_makes_a_binary_that_runs() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping build_makes_a_binary_that_runs");
        return;
    }
    let (dir, db) = gadt_codebase("build");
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
    let _ = std::fs::remove_dir_all(&dir);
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
fn eval_and_build_need_an_existing_codebase() {
    let dir = temp_dir("no-codebase");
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
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn splice_output_comes_before_the_program_output() {
    let dir = temp_dir("splice-order");
    let db = dir.join("code.db").to_string_lossy().into_owned();
    let src = dir.join("k.alang");
    std::fs::write(
        &src,
        "(def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))",
    )
    .unwrap();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    let o = alang(&[
        "eval",
        "--codebase",
        &db,
        "(let ((u (println \"main\"))) k)",
    ]);
    assert_eq!(o.status.code(), Some(0), "stderr: {}", stderr(&o));
    assert_eq!(stdout(&o), "gen\nmain\n1 : Int\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn build_refuses_to_overwrite_the_codebase() {
    let (dir, db) = gadt_codebase("build-clobber");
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
    let _ = std::fs::remove_dir_all(&dir);
}
