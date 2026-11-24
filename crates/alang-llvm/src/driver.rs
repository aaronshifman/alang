//! Finding clang and compiling a module with the runtime.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_syntax::Diagnostic;

/// The C runtime, compiled into every binary.
pub const RUNTIME_C: &str = include_str!("../runtime.c");

/// The clang to build with: the `ALANG_CLANG` environment variable when it is set (the path to a
/// clang binary; `None` if no file is there, without falling back to `PATH`), otherwise the
/// first `clang` on `PATH`.
pub fn find_clang() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("ALANG_CLANG") {
        let p = PathBuf::from(p);
        return p.is_file().then_some(p);
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join("clang"))
        .find(|p| p.is_file())
}

static BUILD: AtomicUsize = AtomicUsize::new(0);

/// A build directory, removed on every path out of `compile`.
struct BuildDir(PathBuf);

impl Drop for BuildDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The sanitizer `ALANG_SANITIZE` asks for, if any (`thread` or `address`; see `compile_with`).
pub(crate) fn sanitize_from_env() -> Option<String> {
    std::env::var("ALANG_SANITIZE").ok()
}

/// Compiles `ll` with the runtime into the executable `out`, with the sanitizer named by the
/// `ALANG_SANITIZE` environment variable, if any.
pub fn compile(ll: &str, out: &Path) -> Result<(), Diagnostic> {
    compile_with(ll, out, sanitize_from_env().as_deref())
}

/// Compiles `ll` with the runtime into the executable `out`. `sanitize` = `thread` or `address`
/// builds with that sanitizer (`-fsanitize=…`, `-g`, `-O1`); any other value is ignored.
pub fn compile_with(ll: &str, out: &Path, sanitize: Option<&str>) -> Result<(), Diagnostic> {
    let sanitize = sanitize.filter(|k| matches!(*k, "thread" | "address"));
    let mut flags: Vec<String> = match sanitize {
        Some(k) => vec![format!("-fsanitize={k}"), "-g".into(), "-O1".into()],
        None => vec!["-O2".into()],
    };
    // C4: alang frames unwind through runtime C frames (spec 6.2, plan B1).
    flags.extend(["-fexceptions".into(), "-funwind-tables".into()]);
    let clang = find_clang().ok_or_else(|| {
        Diagnostic::new(
            "build.no_clang",
            "clang is not on PATH (or ALANG_CLANG does not name a file)",
        )
        .hint("install clang (LLVM 17 or newer) and retry, or set ALANG_CLANG to its path")
    })?;
    let dir = BuildDir(std::env::temp_dir().join(format!(
        "alang-build-{}-{}",
        std::process::id(),
        BUILD.fetch_add(1, Ordering::SeqCst)
    )));
    let io = |e: std::io::Error| Diagnostic::new("internal", format!("build directory: {e}"));
    std::fs::create_dir_all(&dir.0).map_err(io)?;
    std::fs::write(dir.0.join("app.ll"), ll).map_err(io)?;
    std::fs::write(dir.0.join("runtime.c"), RUNTIME_C).map_err(io)?;
    let run = |extra: &[&str]| -> Result<Output, Diagnostic> {
        let mut cmd = Command::new(&clang);
        cmd.args(&flags)
            .arg("-w")
            .arg(dir.0.join("app.ll"))
            .arg(dir.0.join("runtime.c"))
            .arg("-o")
            .arg(out)
            .args(extra);
        cmd.output().map_err(|e| {
            Diagnostic::new(
                "build.link_failed",
                format!("cannot run `{}`: {e}", clang.display()),
            )
            .hint("check that clang is installed and runnable, or set ALANG_CLANG")
        })
    };
    // Sanitizer runtimes don't link statically.
    let mut o = if cfg!(target_os = "linux") && sanitize.is_some() {
        run(&["-lpthread", "-lm"])?
    } else if cfg!(target_os = "linux") {
        // A static binary runs anywhere; not every system has static libc, so fall back.
        match run(&["-static", "-lpthread", "-lm"])? {
            o if o.status.success() => o,
            _ => run(&["-lpthread", "-lm"])?,
        }
    } else {
        run(&[])?
    };
    if o.status.success() {
        return Ok(());
    }
    o.stderr.truncate(64 * 1024);
    Err(Diagnostic::new(
        "build.link_failed",
        format!(
            "clang failed to compile or link the program:\n{}",
            String::from_utf8_lossy(&o.stderr)
        ),
    )
    .hint(format!(
        "clang is `{}`; it needs LLVM 17 or newer and a working C toolchain (set ALANG_CLANG to use another)",
        clang.display()
    )))
}
