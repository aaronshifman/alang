//! Builds alang-tls's C ABI as a static library for the target (N6 plan A9) and leaves it at
//! OUT_DIR/libalang_tls.a, which driver.rs embeds. A nested `cargo rustc` with its own target
//! directory, a cleared environment (so clippy/test/build share one up-to-date build) and a
//! size-oriented profile (LTO, one codegen unit, panic=abort).
use std::path::PathBuf;
use std::process::Command;

/// The C toolchain's variables (ring's build compiles C with cc-rs), each forwarded as is, with
/// cc-rs's `TARGET_`/`HOST_` prefixes and with the target suffix (`CC_aarch64-apple-darwin`,
/// `CC_aarch64_apple_darwin`). None of them carries clippy's wrappers, so they don't disturb the
/// nested fingerprint.
const TOOLCHAIN: &[&str] = &["CC", "CXX", "CFLAGS", "CXXFLAGS", "AR", "ARFLAGS", "RANLIB"];

fn main() {
    let env = |k: &str| std::env::var_os(k).unwrap_or_else(|| panic!("cargo did not set {k}"));
    let out = PathBuf::from(env("OUT_DIR"));
    let manifest = PathBuf::from(env("CARGO_MANIFEST_DIR"));
    let target_triple = env("TARGET").into_string().expect("TARGET is not UTF-8");
    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let ws = manifest.join("../..");
    for p in [
        "../alang-tls/src",
        "../alang-tls/Cargo.toml",
        "../../Cargo.lock",
        "../../Cargo.toml",
        "build.rs",
    ] {
        println!("cargo:rerun-if-changed={}", manifest.join(p).display());
    }
    // OUT_DIR is <target>/[<triple>/]<profile>/build/alang-llvm-<hash>/out: share
    // <target>/alang-tls across profiles and commands. Anything else gets its own directory.
    let target = match out.ancestors().nth(2) {
        Some(b) if b.file_name().is_some_and(|n| n == "build") => out.ancestors().nth(4),
        _ => None,
    }
    .map(|t| t.join("alang-tls"))
    .unwrap_or_else(|| out.join("alang-tls"));

    let mut cmd = Command::new(env("CARGO"));
    cmd.env_clear();
    let mut keep: Vec<String> = [
        "PATH",
        "HOME",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "RUSTUP_TOOLCHAIN",
        "CARGO_NET_OFFLINE",
        "CARGO_MAKEFLAGS",
        "TMPDIR",
        "RUSTC",
    ]
    .map(String::from)
    .to_vec();
    // The C toolchain's: a change to them rebuilds the archive.
    let mut cc: Vec<String> = vec!["SDKROOT".into(), "DEVELOPER_DIR".into()];
    for t in TOOLCHAIN {
        cc.extend([
            t.to_string(),
            format!("TARGET_{t}"),
            format!("HOST_{t}"),
            format!("{t}_{target_triple}"),
            format!("{t}_{}", target_triple.replace('-', "_")),
        ]);
    }
    for k in &cc {
        println!("cargo:rerun-if-env-changed={k}");
    }
    keep.extend(cc);
    for k in &keep {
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
        "--target",
        &target_triple,
        "--manifest-path",
    ])
    .arg(ws.join("Cargo.toml"))
    .env("CARGO_TARGET_DIR", &target)
    .env("CARGO_PROFILE_RELEASE_LTO", "fat")
    .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "1")
    .env("CARGO_PROFILE_RELEASE_PANIC", "abort")
    .env("CARGO_PROFILE_RELEASE_DEBUG", "false")
    // Its stdout to our stderr, so nothing it prints reads as a `cargo:` directive.
    .stdout(std::io::stderr());
    if target_os == "macos" {
        // Else ld warns that ring's objects target a newer macOS than the program.
        cmd.env("MACOSX_DEPLOYMENT_TARGET", "11.0");
    }
    let st = cmd.status().unwrap_or_else(|e| {
        panic!(
            "alang-llvm's build.rs could not run cargo ({:?}) to build libalang_tls.a: {e}",
            env("CARGO")
        )
    });
    assert!(
        st.success(),
        "building libalang_tls.a (nested `cargo rustc -p alang-tls`, target dir {}) failed; see \
         its output above. Likely causes: the registry isn't fetched and the build is offline \
         (run `cargo fetch --locked`), no working C compiler for ring (set CC), or a stale \
         Cargo.lock that no longer matches Cargo.toml (the nested build is --locked)",
        target.display()
    );
    let lib = target
        .join(&target_triple)
        .join("release")
        .join("libalang_tls.a");
    let dst = out.join("libalang_tls.a");
    std::fs::copy(&lib, &dst)
        .unwrap_or_else(|e| panic!("copying {} to {} failed: {e}", lib.display(), dst.display()));
    match Command::new("strip").arg("-S").arg(&dst).status() {
        Ok(s) if s.success() => {}
        _ => println!("cargo:warning=strip -S failed; libalang_tls.a keeps its debug info"),
    }
}
