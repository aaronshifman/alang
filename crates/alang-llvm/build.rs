//! Builds alang-tls's C ABI as a static library for the host (N6 plan A9) and leaves it at
//! OUT_DIR/libalang_tls.a, which driver.rs embeds. A nested `cargo rustc` with its own target
//! directory, a cleared environment (so clippy/test/build share one up-to-date build) and a
//! size-oriented profile (LTO, one codegen unit, panic=abort).
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let ws = manifest.join("../..");
    for p in [
        "../alang-tls/src",
        "../alang-tls/Cargo.toml",
        "../../Cargo.lock",
        "build.rs",
    ] {
        println!("cargo:rerun-if-changed={}", manifest.join(p).display());
    }
    // OUT_DIR is <target>/<profile>/build/alang-llvm-<hash>/out.
    let target = out
        .ancestors()
        .nth(4)
        .map(|t| t.join("alang-tls"))
        .unwrap_or_else(|| out.join("alang-tls"));
    let mut cmd = Command::new(std::env::var_os("CARGO").unwrap());
    cmd.env_clear();
    for k in [
        "PATH",
        "HOME",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "RUSTUP_TOOLCHAIN",
        "CARGO_NET_OFFLINE",
        "CARGO_MAKEFLAGS",
        "TMPDIR",
        "RUSTC",
    ] {
        if let Some(v) = std::env::var_os(k) {
            cmd.env(k, v);
        }
    }
    cmd.args([
        "rustc",
        "--locked",
        "--release",
        "--lib",
        "-p",
        "alang-tls",
        "--features",
        "capi",
        "--crate-type",
        "staticlib",
        "--manifest-path",
    ])
    .arg(ws.join("Cargo.toml"))
    .env("CARGO_TARGET_DIR", &target)
    .env("CARGO_PROFILE_RELEASE_LTO", "fat")
    .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "1")
    .env("CARGO_PROFILE_RELEASE_PANIC", "abort")
    .env("CARGO_PROFILE_RELEASE_DEBUG", "false");
    // The build script's cfg is the host's, which is right: native builds are host-only.
    if cfg!(target_os = "macos") {
        cmd.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
    let st = cmd.status().expect("cannot run cargo to build alang-tls");
    assert!(st.success(), "building libalang_tls.a failed (see above)");
    let dst = out.join("libalang_tls.a");
    std::fs::copy(target.join("release/libalang_tls.a"), &dst).expect("libalang_tls.a");
    match Command::new("strip").arg("-S").arg(&dst).status() {
        Ok(s) if s.success() => {}
        _ => println!("cargo:warning=strip -S failed; libalang_tls.a keeps its debug info"),
    }
}
