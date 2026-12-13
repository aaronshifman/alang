//! Finding clang and compiling a module with the runtime.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_syntax::Diagnostic;

/// The C runtime, compiled into every binary.
pub const RUNTIME_C: &str = include_str!("../runtime.c");

/// alang-tls's C ABI as a static library for the host (N6 plan A9, built by build.rs), linked
/// only into programs that use TLS (`uses_tls`).
pub const TLS_LIB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/libalang_tls.a"));

/// The module calls a TLS builtin (plan A10). `emit` declares every prim, so a `declare` line
/// doesn't count.
pub(crate) fn uses_tls(ll: &str) -> bool {
    ll.lines()
        .any(|l| !l.starts_with("declare") && l.contains("@rt_p_tls_"))
}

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
/// builds with that sanitizer (`-fsanitize=…`, `-g`, `-O1`); any other value is ignored. The
/// runtime is compiled once per source, flags and clang into the per-user cache (`cache_dir`).
pub fn compile_with(ll: &str, out: &Path, sanitize: Option<&str>) -> Result<(), Diagnostic> {
    let sanitize = sanitize.filter(|k| matches!(*k, "thread" | "address"));
    let mut flags: Vec<String> = match sanitize {
        Some(k) => vec![format!("-fsanitize={k}"), "-g".into(), "-O1".into()],
        None => vec!["-O2".into()],
    };
    // C4: alang frames unwind through runtime C frames (spec 6.2, plan B1).
    flags.extend(["-fexceptions".into(), "-funwind-tables".into()]);
    // Linux: one section per function and datum, so `--gc-sections` can drop the unused ones.
    if cfg!(target_os = "linux") {
        flags.extend(["-ffunction-sections".into(), "-fdata-sections".into()]);
    }
    // N6 A10: TLS's half of the runtime is compiled only when the program uses it.
    let tls = uses_tls(ll);
    if tls {
        flags.push("-DALANG_TLS".into());
    }
    let clang = find_clang().ok_or_else(|| {
        Diagnostic::new(
            "build.no_clang",
            "clang is not on PATH (or ALANG_CLANG does not name a file)",
        )
        .hint("install clang (LLVM 17 or newer) and retry, or set ALANG_CLANG to its path")
    })?;
    #[allow(clippy::disallowed_methods)] // BuildDir removes itself (tests/driver.rs checks)
    let dir = BuildDir(std::env::temp_dir().join(format!(
        "alang-build-{}-{}",
        std::process::id(),
        BUILD.fetch_add(1, Ordering::SeqCst)
    )));
    let io = |e: std::io::Error| Diagnostic::new("internal", format!("build directory: {e}"));
    std::fs::create_dir_all(&dir.0).map_err(io)?;
    std::fs::write(dir.0.join("app.ll"), ll).map_err(io)?;
    let invoke = |cmd: &mut Command| -> Result<Output, Diagnostic> {
        cmd.output().map_err(|e| {
            Diagnostic::new(
                "build.link_failed",
                format!("cannot run `{}`: {e}", clang.display()),
            )
            .hint("check that clang is installed and runnable, or set ALANG_CLANG")
        })
    };
    // The archive and its link flags (A10). Dead stripping keeps only the parts used, of the
    // runtime too, so every build dead-strips: on macOS that also drops the libc imports of unused
    // runtime code, which dyld would otherwise bind at startup.
    let strip = if cfg!(target_os = "macos") {
        "-Wl,-dead_strip"
    } else {
        "-Wl,--gc-sections"
    };
    let mut link: Vec<OsString> = vec![strip.into()];
    if tls {
        let lib = dir.0.join("libalang_tls.a");
        std::fs::write(&lib, TLS_LIB).map_err(io)?;
        link.push(lib.into_os_string());
        if cfg!(target_os = "macos") {
            link.extend(
                ["-framework", "Security", "-framework", "CoreFoundation"].map(OsString::from),
            );
        } else {
            link.extend(["-lpthread", "-lm", "-ldl"].map(OsString::from));
        }
    }
    let runtime = match cached_runtime(&clang, &flags, &invoke)? {
        Some(obj) => obj,
        None => {
            let src = dir.0.join("runtime.c");
            std::fs::write(&src, RUNTIME_C).map_err(io)?;
            src
        }
    };
    let run = |extra: &[&str]| -> Result<Output, Diagnostic> {
        invoke(
            Command::new(&clang)
                .args(&flags)
                .arg("-w")
                .arg(dir.0.join("app.ll"))
                .arg(&runtime)
                .args(&link)
                .arg("-o")
                .arg(out)
                .args(extra),
        )
    };
    // Sanitizer runtimes don't link statically.
    let o = if cfg!(target_os = "linux") && sanitize.is_some() {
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
    Err(clang_failed(&clang, o))
}

/// clang's failure as `build.link_failed`, with (the first 64 KiB of) its stderr.
fn clang_failed(clang: &Path, mut o: Output) -> Diagnostic {
    o.stderr.truncate(64 * 1024);
    Diagnostic::new(
        "build.link_failed",
        format!(
            "clang failed to compile or link the program:\n{}",
            String::from_utf8_lossy(&o.stderr)
        ),
    )
    .hint(format!(
        "clang is `{}`; it needs LLVM 17 or newer and a working C toolchain (set ALANG_CLANG to use another)",
        clang.display()
    ))
}

/// The per-user cache directory for compiled runtimes: `$XDG_CACHE_HOME/alang`, else
/// `$HOME/.cache/alang`. Per-user rather than the shared temp dir, so no one else can plant an
/// object there.
fn cache_dir() -> Option<PathBuf> {
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".cache")))?;
    Some(base.join("alang"))
}

/// The runtime compiled to an object with `flags` by `clang`, from the cache, compiling it into
/// the cache on a miss. The key covers the runtime's source, the flags and the clang binary
/// (path, size and modification time), so an edit to any of them is a miss. `None` (the caller
/// compiles `runtime.c` with the program instead) when there is no usable cache directory; a
/// runtime clang rejects is clang's error.
fn cached_runtime(
    clang: &Path,
    flags: &[String],
    invoke: &dyn Fn(&mut Command) -> Result<Output, Diagnostic>,
) -> Result<Option<PathBuf>, Diagnostic> {
    let Some(dir) = cache_dir() else {
        return Ok(None);
    };
    let mut key = blake3::Hasher::new();
    key.update(RUNTIME_C.as_bytes());
    for f in flags {
        key.update(f.as_bytes()).update(b"\0");
    }
    key.update(clang.as_os_str().as_encoded_bytes());
    if let Ok(m) = std::fs::metadata(clang) {
        key.update(&m.len().to_le_bytes());
        if let Ok(t) = m.modified().and_then(|t| {
            t.duration_since(std::time::UNIX_EPOCH)
                .map_err(std::io::Error::other)
        }) {
            key.update(&t.as_nanos().to_le_bytes());
        }
    }
    let obj = dir.join(format!("runtime-{}.o", &key.finalize().to_hex()[..32]));
    if obj.is_file() {
        return Ok(Some(obj));
    }
    if std::fs::create_dir_all(&dir).is_err() {
        return Ok(None);
    }
    // Compile under a name of our own and rename it into place, so concurrent builds never see
    // a half-written object.
    let n = BUILD.fetch_add(1, Ordering::SeqCst);
    let tmp = dir.join(format!("runtime-{}-{n}.tmp", std::process::id()));
    let src = dir.join(format!("runtime-{}-{n}.c", std::process::id()));
    if std::fs::write(&src, RUNTIME_C).is_err() {
        return Ok(None);
    }
    let o = invoke(
        Command::new(clang)
            .args(flags)
            .arg("-w")
            .arg("-c")
            .arg(&src)
            .arg("-o")
            .arg(&tmp),
    );
    let _ = std::fs::remove_file(&src);
    let o = match o {
        Ok(o) => o,
        Err(d) => {
            let _ = std::fs::remove_file(&tmp);
            return Err(d);
        }
    };
    if !o.status.success() {
        let _ = std::fs::remove_file(&tmp);
        return Err(clang_failed(clang, o));
    }
    if std::fs::rename(&tmp, &obj).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return Ok(None);
    }
    Ok(Some(obj))
}

#[cfg(test)]
mod tests {
    use super::uses_tls;

    #[test]
    fn uses_tls_ignores_declarations() {
        let declared = "declare i64 @rt_p_tls_connect(i32, i64, i64, i64)\ndefine i64 @main() {\n  ret i64 0\n}\n";
        assert!(!uses_tls(declared));
        let called = format!(
            "{declared}define i64 @f() {{\n  %r = call i64 @rt_p_tls_connect(i32 1, i64 0, i64 0, i64 0)\n  ret i64 %r\n}}\n"
        );
        assert!(uses_tls(&called));
    }
}
