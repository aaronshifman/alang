//! `alang check --prove`: SMT proofs on the command line (V5).

use std::path::PathBuf;
use std::process::{Command, Output};

const ALANG: &str = env!("CARGO_BIN_EXE_alang");

const PROGRAM: &str = "(law add-commutes (fn (a b) (eq (+ a b) (+ b a))))
(law and-commutes (fn (a b) (eq (if a b false) (if b a false))))
(law strings (fn (s) (>= (string-length s) 0)))
(law rare (fn (x) (not (eq x 123456789))))";

/// A fresh codebase with [`PROGRAM`] defined in it, and its path.
fn codebase(tag: &str) -> (PathBuf, String) {
    let dir = std::env::temp_dir().join(format!("alang-cli-prove-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("prog.alang");
    std::fs::write(&src, PROGRAM).unwrap();
    let db = dir.join("c.db").to_string_lossy().into_owned();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()], None);
    assert!(o.status.success(), "{}", stderr(&o));
    (dir, db)
}

/// Runs `alang`, with `ALANG_SMT` set to `smt` when given (else inherited), a pinned solver
/// time and no query dumps.
fn alang(args: &[&str], smt: Option<&str>) -> Output {
    let mut c = Command::new(ALANG);
    c.args(args)
        .env("ALANG_CHECK_TIME_MS", "60000")
        .env("ALANG_SMT_TIME_MS", "2000")
        .env_remove("ALANG_SMT_DUMP");
    if let Some(smt) = smt {
        c.env("ALANG_SMT", smt);
    }
    c.output().unwrap()
}
fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn prove_prints_proved_and_keeps_the_exit_status() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let (dir, db) = codebase("proved");
    let o = alang(
        &["check", "--codebase", &db, "--prove", "add-commutes"],
        None,
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "add-commutes: passed (proved)\n");
    // `--prove` composes with `--exhaustive`.
    let o = alang(
        &[
            "check",
            "--codebase",
            &db,
            "--exhaustive",
            "--prove",
            "and-commutes",
        ],
        None,
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "and-commutes: passed (proved)\n");
    // Outside the fragment: the sampled evidence stays, and the line says why.
    let o = alang(&["check", "--codebase", &db, "--prove", "strings"], None);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let line = stdout(&o);
    assert!(
        line.starts_with("strings: passed (sampled, ")
            && line.contains("; proof: not_attempted (uses String in strings)"),
        "{line}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A counterexample sampling misses but the solver finds fails the check, and the line says
/// the solver found it.
#[test]
fn prove_reports_a_refutation_found_by_the_solver() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let (dir, db) = codebase("refuted");
    let o = alang(&["check", "--codebase", &db, "--prove", "rare"], None);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert_eq!(
        stdout(&o),
        "rare: failed with 123456789 (found by the solver); proof: refuted\n"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// With no solver, a property keeps its evidence and says `no_solver`; the exit status is
/// unchanged.
#[test]
fn prove_without_a_solver_says_so() {
    let (dir, db) = codebase("no-solver");
    let o = alang(
        &["check", "--codebase", &db, "--prove", "add-commutes"],
        Some("none"),
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let line = stdout(&o);
    assert!(
        line.starts_with("add-commutes: passed (sampled, ")
            && line.contains("; proof: no_solver (")
            && line.contains("ALANG_SMT=none"),
        "{line}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn prove_usage_errors_are_status_2() {
    let (dir, db) = codebase("usage");
    for (args, says) in [
        (
            vec![
                "check",
                "--codebase",
                &db,
                "--prove",
                "--adequacy",
                "add-commutes",
            ],
            "`--prove` does not apply to `--adequacy`",
        ),
        (
            vec!["eval", "--codebase", &db, "1", "--prove"],
            "only `check` takes `--prove`",
        ),
    ] {
        let o = alang(&args, Some("none"));
        assert_eq!(o.status.code(), Some(2), "{args:?}: {}", stderr(&o));
        assert!(stderr(&o).contains(says), "{args:?}: {}", stderr(&o));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// V6 A20: a caller whose call-site checks could not run gets a `note` line.
#[test]
fn prove_notes_callers_whose_preconditions_are_unchecked() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let (dir, db) = codebase("preconditions");
    let src = dir.join("shout.alang");
    std::fs::write(
        &src,
        "(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def shout (fn (s n) (if (eq (string-length s) 0) (pred n) n)))
(spec shout : (-> String Int Int) (prop any (fn (s n) (eq (shout s n) (shout s n)))))",
    )
    .unwrap();
    let o = alang(&["define", "--codebase", &db, src.to_str().unwrap()], None);
    assert!(o.status.success(), "{}", stderr(&o));
    let o = alang(&["check", "--codebase", &db, "--prove", "shout"], None);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(
        out.lines()
            .any(|l| l == "note check.preconditions_unchecked: `shout` (uses String in shout)"),
        "{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
