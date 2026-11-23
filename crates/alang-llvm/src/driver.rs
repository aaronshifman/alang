//! Finding clang and compiling a module with the runtime.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_syntax::Diagnostic;

/// The C runtime, compiled into every binary.
pub const RUNTIME_C: &str = include_str!("../runtime.c");

pub fn find_clang() -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join("clang"))
        .find(|p| p.is_file())
}

static BUILD: AtomicUsize = AtomicUsize::new(0);

/// Compiles `ll` with the runtime into the executable `out`.
pub fn compile(ll: &str, out: &Path) -> Result<(), Diagnostic> {
    let clang = find_clang().ok_or_else(|| {
        Diagnostic::new("build.no_clang", "clang is not on PATH")
            .hint("install clang (LLVM 17 or newer) and retry")
    })?;
    let dir = std::env::temp_dir().join(format!(
        "alang-build-{}-{}",
        std::process::id(),
        BUILD.fetch_add(1, Ordering::SeqCst)
    ));
    let io = |e: std::io::Error| Diagnostic::new("internal", format!("build directory: {e}"));
    std::fs::create_dir_all(&dir).map_err(io)?;
    std::fs::write(dir.join("app.ll"), ll).map_err(io)?;
    std::fs::write(dir.join("runtime.c"), RUNTIME_C).map_err(io)?;
    let mut cmd = Command::new(clang);
    cmd.args(["-O2", "-w"])
        .arg(dir.join("app.ll"))
        .arg(dir.join("runtime.c"))
        .arg("-o")
        .arg(out);
    if cfg!(target_os = "linux") {
        cmd.args(["-static", "-lpthread", "-lm"]);
    }
    let o = cmd.output().map_err(io)?;
    let _ = std::fs::remove_dir_all(&dir);
    if o.status.success() {
        Ok(())
    } else {
        Err(Diagnostic::new(
            "internal",
            format!("clang failed:\n{}", String::from_utf8_lossy(&o.stderr)),
        ))
    }
}
