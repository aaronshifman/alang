//! The embedded TLS archive (N6 plan A9): what alang-llvm's build.rs built. In its own binary,
//! apart from driver.rs's process-wide environment changes.

use alang_llvm::TLS_LIB;

#[test]
fn the_tls_archive_is_embedded() {
    assert!(TLS_LIB.len() > 1_000_000, "{} bytes", TLS_LIB.len());
    assert!(TLS_LIB.starts_with(b"!<arch>\n"));
}

#[test]
fn the_tls_archive_exports_the_abi() {
    let dir = std::env::temp_dir().join(format!("alang-tlslib-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("libalang_tls.a");
    std::fs::write(&lib, TLS_LIB).unwrap();
    let out = std::process::Command::new("nm")
        .arg("-g")
        .arg(&lib)
        .output();
    let _ = std::fs::remove_dir_all(&dir);
    let Ok(out) = out else {
        eprintln!("warning: nm not found; skipping");
        return;
    };
    // Apple's nm exits non-zero on compiler_builtins' members (it can't parse their embedded
    // `__bitcode` section, which is newer LLVM than its own) but still lists every symbol.
    let syms = String::from_utf8_lossy(&out.stdout);
    let err = String::from_utf8_lossy(&out.stderr);
    let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
    for f in [
        "new", "feed", "take", "sent", "read", "write", "close", "wants", "error", "info", "free",
    ] {
        let want = format!(" T {prefix}alang_tls_{f}");
        assert!(
            syms.lines()
                .any(|l| l.contains(&want) && l.ends_with(&want[3..])),
            "{want} is missing from libalang_tls.a (nm: {err})"
        );
    }
}
