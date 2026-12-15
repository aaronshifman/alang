#![allow(dead_code)]
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// The `alang` binary next to this package's own binaries, built on first use (an integration
/// test only gets `CARGO_BIN_EXE_*` for its own package's bins).
pub fn alang() -> &'static Path {
    static P: OnceLock<PathBuf> = OnceLock::new();
    P.get_or_init(|| {
        let dir = Path::new(env!("CARGO_BIN_EXE_alang-bench"))
            .parent()
            .unwrap();
        let exe = dir.join(if cfg!(windows) { "alang.exe" } else { "alang" });
        if !exe.exists() {
            let mut c = std::process::Command::new(env!("CARGO"));
            c.args(["build", "-p", "alang-cli", "--bin", "alang"]);
            if dir.file_name().is_some_and(|n| n == "release") {
                c.arg("--release");
            }
            assert!(c.status().unwrap().success(), "building alang failed");
        }
        assert!(exe.exists(), "{} missing", exe.display());
        exe
    })
}

pub fn bench() -> &'static str {
    env!("CARGO_BIN_EXE_alang-bench")
}

pub fn stub() -> &'static str {
    env!("CARGO_BIN_EXE_bm1-stub-claude")
}

pub fn write_task(
    root: &Path,
    id: &str,
    prompt: &str,
    check: &str,
    setup: Option<&str>,
) -> PathBuf {
    let d = root.join(id);
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join("prompt.md"), prompt).unwrap();
    std::fs::write(d.join("check.al"), check).unwrap();
    if let Some(s) = setup {
        std::fs::write(d.join("setup.al"), s).unwrap();
    }
    d
}
