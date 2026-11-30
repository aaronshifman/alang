#![allow(dead_code)]
//! Helpers for native tests that build once and run a binary many times.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use alang_interp::{Config, EvalOutcome, eval};
use alang_llvm::{build, build_sanitized as build_sanitized_with, find_clang};
use alang_store::Codebase;

static N: AtomicUsize = AtomicUsize::new(0);

pub fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping native tests");
    }
    ok
}

/// A sanitizer test can't run here: it is skipped with `msg`, unless ALANG_REQUIRE_SANITIZERS=1
/// (scripts/sanitize-linux.sh sets it), where a skip is a failure.
pub fn sanitizer_skip(msg: &str) {
    if std::env::var("ALANG_REQUIRE_SANITIZERS").is_ok_and(|v| v == "1") {
        panic!("ALANG_REQUIRE_SANITIZERS=1, but {msg}");
    }
    eprintln!("warning: {msg}; skipping");
}

/// A built program in a temporary directory, removed when dropped.
pub struct Binary {
    dir: PathBuf,
    pub path: PathBuf,
}

impl Drop for Binary {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

pub fn codebase(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{ds:#?}"));
    c
}

fn fresh_dir() -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "alang-conc-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

pub fn build_main(c: &Codebase) -> Binary {
    let dir = fresh_dir();
    let path = dir.join("prog");
    build(c, "main", &path).unwrap_or_else(|ds| panic!("{ds:#?}"));
    Binary { dir, path }
}

/// `build_main`, with the LLVM IR passed through `edit` before it is compiled.
pub fn build_main_edited(c: &Codebase, edit: impl Fn(&str) -> String) -> Binary {
    let dir = fresh_dir();
    let path = dir.join("prog");
    let ll = build(c, "main", &path)
        .unwrap_or_else(|ds| panic!("{ds:#?}"))
        .ll;
    alang_llvm::compile(&edit(&ll), &path).unwrap_or_else(|d| panic!("{d:#?}"));
    Binary { dir, path }
}

/// `build_main` with the sanitizer `kind` (`thread` or `address`).
pub fn build_sanitized(c: &Codebase, kind: &str) -> Binary {
    let dir = fresh_dir();
    let path = dir.join("prog");
    build_sanitized_with(c, "main", &path, kind).unwrap_or_else(|ds| panic!("{ds:#?}"));
    Binary { dir, path }
}

pub struct Run {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
}

/// Runs `bin` with `ALANG_THREADS=threads` and the leak check, from `cwd`, killing it (and
/// failing) after `limit`.
pub fn run_with_timeout(bin: &Path, threads: usize, cwd: &Path, limit: Duration) -> Run {
    run_with_env(bin, &threads.to_string(), cwd, limit)
}

/// Like `run_with_timeout`, with `ALANG_THREADS` set to the raw string `threads`.
pub fn run_with_env(bin: &Path, threads: &str, cwd: &Path, limit: Duration) -> Run {
    run_with_args(bin, threads, &[], &[], cwd, limit)
}

/// Like `run_with_env`, passing `args` to the program and setting `env`.
pub fn run_with_args(
    bin: &Path,
    threads: &str,
    args: &[String],
    env: &[(&str, String)],
    cwd: &Path,
    limit: Duration,
) -> Run {
    let mut child = Command::new(bin)
        .args(args)
        .envs(env.iter().map(|(k, v)| (k, v)))
        .current_dir(cwd)
        .env("ALANG_THREADS", threads)
        .env("ALANG_CHECK_LEAKS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = child.stdout.take().unwrap();
    let mut err = child.stderr.take().unwrap();
    let o = std::thread::spawn(move || {
        let mut s = String::new();
        out.read_to_string(&mut s).ok();
        s
    });
    let e = std::thread::spawn(move || {
        let mut s = String::new();
        err.read_to_string(&mut s).ok();
        s
    });
    let start = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break s;
        }
        if start.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "{} hung for {limit:?} with ALANG_THREADS={threads}",
                bin.display()
            );
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    Run {
        stdout: o.join().unwrap(),
        stderr: e.join().unwrap(),
        code: status.code().unwrap_or(-1),
    }
}

pub const LIMIT: Duration = Duration::from_secs(120);

pub fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The interpreter's configuration for parity checks: the defaults, with a wall-clock timeout
/// wide enough for a loaded machine (steps and every other limit are unchanged).
pub fn interp_config() -> Config {
    Config {
        timeout: Duration::from_secs(120),
        ..Config::default()
    }
}

/// What the interpreter prints for `(main unit)`: stdout, or the fault code.
pub fn interp(c: &alang_store::Codebase) -> Result<String, String> {
    match eval(c, "(main unit)", &interp_config()) {
        Ok(e) => {
            assert_eq!(e.outcome, EvalOutcome::Value("unit".into()));
            Ok(e.stdout)
        }
        Err(ds) => Err(ds[0].code.to_string()),
    }
}

/// `src` prints the same natively (1, 2 and 8 workers, several runs each) as in the interpreter.
/// When `fresh` is given, that directory is emptied before every run, interpreter and native alike.
pub fn agrees_with(src: &str, fresh: Option<&std::path::Path>) -> String {
    let reset = || {
        if let Some(d) = fresh {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).unwrap();
        }
    };
    let c = codebase(src);
    reset();
    let want = interp(&c).unwrap_or_else(|code| panic!("interpreter faulted: {code}"));
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        for _ in 0..if threads == 1 { 1 } else { 5 } {
            reset();
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (want.as_str(), "", 0),
                "ALANG_THREADS={threads}: {src}"
            );
        }
    }
    want
}

pub fn agrees(src: &str) -> String {
    agrees_with(src, None)
}

pub fn agrees_in(src: &str, dir: &std::path::Path) -> String {
    agrees_with(src, Some(dir))
}

/// Fault codes agree with the interpreter, natively under 1 and 8 workers. The fault is all of
/// stderr, so the leak check that runs before it is printed (C4 plan, B5) found nothing.
pub fn faults_alike(src: &str, code: &str) -> String {
    let c = codebase(src);
    assert_eq!(interp(&c), Err(code.to_string()), "interpreter: {src}");
    let b = build_main(&c);
    let mut msg = String::new();
    for threads in [1, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(r.code, 101, "{src}: {}", r.stderr);
        assert!(
            r.stderr.starts_with(&format!("error[{code}]: ")),
            "{src}: {}",
            r.stderr
        );
        // One line (a deadlock report lists the blocked tasks on indented lines after it), so a
        // leak report or a second fault can't hide behind the fault.
        let extra = r
            .stderr
            .lines()
            .skip(1)
            .filter(|l| code != "deadlock" || !l.starts_with("  "));
        assert_eq!(extra.count(), 0, "{src}: {}", r.stderr);
        msg = r.stderr;
    }
    msg
}
