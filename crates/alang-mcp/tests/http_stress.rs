//! The HTTP server stress program (N7a plan Task 15, spec §8.10):
//! `alang-interp/tests/concurrent/http_stress.alang`, natively and under ThreadSanitizer and
//! AddressSanitizer. It uses std.http, which neither concurrency corpus has (their codebases hold
//! no std), so it runs here, from an image with std installed, and not in either corpus (N4
//! Task 12's rule). scripts/sanitize-linux.sh runs these tests and the program in Linux.
//!
//! One scope serves a router (`/` a Full body, `/s` a 4-piece stream, `/slow` after a 5 ms sleep,
//! `/boom` a panic that `recover` turns into a 500) on 127.0.0.1:0 with max-connections 256; 200
//! client tasks each send 10 requests over one keep-alive connection with raw `tcp-write` and
//! read them with `response-parser`/`parse-response`, cycling through the routes; every 7th
//! client drops its connection mid-response. Then `server-stop 2000`. It prints the counts of
//! 200s, chunked bodies, 500s and errors, the stop's result and the run's.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

fn program() -> (Codebase, String) {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../alang-interp/tests/concurrent/http_stress.alang");
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c.define(&std::fs::read_to_string(&p).unwrap())
        .unwrap_or_else(|ds| panic!("{ds:#?}"));
    (c, std::fs::read_to_string(p.with_extension("out")).unwrap())
}

/// A directory under the system temp dir, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        let p =
            std::env::temp_dir().join(format!("alang-http-stress-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Run {
    stdout: String,
    stderr: String,
    code: Option<i32>,
}

/// Runs `prog` with `ALANG_THREADS=threads`, the leak check and `env`, killing it after 600 s
/// (sanitized builds are slow), so a hang fails the test rather than the run.
fn run(prog: &Path, threads: usize, env: &[(&str, String)]) -> Run {
    let mut child = Command::new(prog)
        .env("ALANG_THREADS", threads.to_string())
        .env("ALANG_CHECK_LEAKS", "1")
        .envs(env.iter().map(|(k, v)| (k, v)))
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
    let t0 = Instant::now();
    let code = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break s.code();
        }
        if t0.elapsed() > Duration::from_secs(600) {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    Run {
        stdout: o.join().unwrap(),
        stderr: e.join().unwrap(),
        code,
    }
}

/// Natively, under 1, 2 and 8 workers and several runs, the program prints its `.out` and leaks
/// nothing. Skipped, with a warning, without clang.
#[test]
fn http_stress_runs_natively() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping http_stress");
        return;
    }
    let (c, want) = program();
    let dir = TempDir::new("native");
    let prog = dir.0.join("prog");
    alang_llvm::build(&c, "main", &prog).unwrap_or_else(|ds| panic!("{ds:#?}"));
    for threads in [1, 2, 8] {
        for _ in 0..if threads == 1 { 2 } else { 5 } {
            let r = run(&prog, threads, &[]);
            assert_eq!(
                (r.stdout.as_str(), r.code),
                (want.as_str(), Some(0)),
                "ALANG_THREADS={threads}: {}",
                r.stderr
            );
        }
    }
}

/// With ALANG_SANITIZE=thread the program runs clean under ThreadSanitizer. Skipped where a
/// trivial sanitized binary doesn't run (as alang-llvm's stress.rs), unless
/// ALANG_REQUIRE_SANITIZERS=1.
#[test]
fn thread_sanitizer() {
    runs_clean_under("thread");
}

/// With ALANG_SANITIZE=address the program runs clean under AddressSanitizer, its leak check
/// included. Skipped as above.
#[test]
fn address_sanitizer() {
    runs_clean_under("address");
}

fn runs_clean_under(kind: &str) {
    if !sanitizer_runs(kind) {
        let msg = format!("-fsanitize={kind} does not run here");
        if std::env::var("ALANG_REQUIRE_SANITIZERS").is_ok_and(|v| v == "1") {
            panic!("ALANG_REQUIRE_SANITIZERS=1, but {msg}");
        }
        eprintln!("warning: {msg}; skipping");
        return;
    }
    let (c, want) = program();
    let dir = TempDir::new(kind);
    let prog = dir.0.join("prog");
    alang_llvm::build_sanitized(&c, "main", &prog, kind).unwrap_or_else(|ds| panic!("{ds:#?}"));
    // False races inside the uninstrumented TLS archive (scripts/tsan.supp says which and why).
    let supp = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/tsan.supp");
    let env = [("TSAN_OPTIONS", format!("suppressions={}", supp.display()))];
    let r = run(&prog, 8, &env);
    assert_eq!(
        (r.stdout.as_str(), r.code),
        (want.as_str(), Some(0)),
        "{kind}: {}",
        r.stderr
    );
    // Any report, and ASan's warning that false positives may follow.
    assert!(
        !r.stderr.contains("Sanitizer") && !r.stderr.contains("ASan is ignoring"),
        "{kind}: {}",
        r.stderr
    );
}

/// Whether a trivial C program built with `-fsanitize=kind` compiles and runs (exit 0), each
/// within 10 s. On macOS 26 with Apple clang 17, TSan segfaults and ASan hangs even on this.
fn sanitizer_runs(kind: &str) -> bool {
    let Some(clang) = alang_llvm::find_clang() else {
        return false;
    };
    let dir = TempDir::new(&format!("probe-{kind}"));
    let src = dir.0.join("probe.c");
    let exe = dir.0.join("probe");
    std::fs::write(&src, "int main(void) { return 0; }\n").is_ok()
        && succeeds_within(
            Command::new(clang)
                .arg(format!("-fsanitize={kind}"))
                .arg(&src)
                .arg("-o")
                .arg(&exe),
        )
        && succeeds_within(&mut Command::new(&exe))
}

fn succeeds_within(cmd: &mut Command) -> bool {
    let Ok(mut child) = cmd.stdout(Stdio::null()).stderr(Stdio::null()).spawn() else {
        return false;
    };
    let t0 = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(s)) => return s.success(),
            Ok(None) if t0.elapsed() < Duration::from_secs(10) => {
                std::thread::sleep(Duration::from_millis(10))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return false;
            }
        }
    }
}
