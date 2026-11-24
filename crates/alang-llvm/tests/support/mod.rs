#![allow(dead_code)]
//! Helpers for native tests that build once and run a binary many times.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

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
    let mut child = Command::new(bin)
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
