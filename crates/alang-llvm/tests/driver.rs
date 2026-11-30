#![allow(clippy::result_large_err)]
//! The clang driver. `clang_failures_and_overrides` is the one test that builds, because it
//! sets `ALANG_CLANG` for the whole process; the archive tests don't run clang.

use alang_llvm::*;

/// Build directories this process left in the temp dir.
fn leftovers() -> Vec<std::path::PathBuf> {
    let prefix = format!("alang-build-{}-", std::process::id());
    std::fs::read_dir(std::env::temp_dir())
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.file_name().to_string_lossy().starts_with(&prefix))
        .map(|e| e.path())
        .collect()
}

#[test]
fn clang_failures_and_overrides() {
    let Some(clang) = find_clang() else {
        eprintln!("warning: clang not found; skipping driver tests");
        return;
    };
    let dir = std::env::temp_dir().join(format!("alang-driver-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let cache = dir.join("cache");
    // SAFETY: this test binary runs this one test, on one thread.
    unsafe { std::env::set_var("XDG_CACHE_HOME", &cache) };
    let cached = || -> Vec<String> {
        let mut v: Vec<String> = std::fs::read_dir(cache.join("alang"))
            .map(|r| {
                r.map(|e| e.unwrap().file_name().into_string().unwrap())
                    .collect()
            })
            .unwrap_or_default();
        v.sort();
        v
    };

    // Invalid IR: clang's own error comes back as build.link_failed, and no build dir is left.
    let d = compile("this is not LLVM IR", &dir.join("p")).unwrap_err();
    assert_eq!(d.code, "build.link_failed");
    assert!(
        d.message.contains("this is not LLVM IR") || d.message.contains("error"),
        "{d:?}"
    );
    assert!(d.hint.is_some());
    assert_eq!(leftovers(), Vec::<std::path::PathBuf>::new());

    // The runtime compiled into the cache once, and later builds reuse it.
    let objs = cached();
    assert_eq!(objs.len(), 1, "{objs:?}");
    assert!(
        objs[0].starts_with("runtime-") && objs[0].ends_with(".o"),
        "{objs:?}"
    );
    let first = std::fs::metadata(cache.join("alang").join(&objs[0]))
        .unwrap()
        .modified()
        .unwrap();
    let d = compile("this is not LLVM IR either", &dir.join("p")).unwrap_err();
    assert_eq!(d.code, "build.link_failed");
    assert_eq!(cached(), objs);
    let again = std::fs::metadata(cache.join("alang").join(&objs[0]))
        .unwrap()
        .modified()
        .unwrap();
    assert_eq!(first, again);

    // ALANG_CLANG overrides PATH.
    let fake = dir.join("fake-clang");
    std::fs::write(&fake, "#!/bin/sh\necho 'fake clang says no' >&2\nexit 1\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    // SAFETY: this test binary runs this one test, on one thread.
    unsafe { std::env::set_var("ALANG_CLANG", &fake) };
    assert_eq!(find_clang(), Some(fake.clone()));
    let d = compile("", &dir.join("p")).unwrap_err();
    assert_eq!(d.code, "build.link_failed");
    assert!(d.message.contains("fake clang says no"), "{d:?}");
    assert_eq!(leftovers(), Vec::<std::path::PathBuf>::new());
    // A clang that rejects the runtime leaves nothing in the cache.
    assert_eq!(cached(), objs);

    // An ALANG_CLANG that is not a file means no clang, not a fallback to PATH.
    unsafe { std::env::set_var("ALANG_CLANG", dir.join("missing")) };
    assert_eq!(find_clang(), None);
    assert_eq!(
        compile("", &dir.join("p")).unwrap_err().code,
        "build.no_clang"
    );

    unsafe { std::env::remove_var("ALANG_CLANG") };
    unsafe { std::env::remove_var("XDG_CACHE_HOME") };
    assert_eq!(find_clang(), Some(clang));

    // A program without TLS links no archive (N6 plan A10): it stays small.
    let mut cb = alang_store::Codebase::open_in_memory().unwrap();
    cb.define("(def main (fn () (println \"hello\")))").unwrap();
    let hello = dir.join("hello");
    let built = build(&cb, "main", &hello).unwrap_or_else(|ds| panic!("{ds:#?}"));
    assert!(built.ll.contains("declare") && built.ll.contains("@rt_p_tls_"));
    let size = std::fs::metadata(&hello).unwrap().len();
    assert!(size < 1_000_000, "hello world is {size} bytes");
    let _ = std::fs::remove_dir_all(&dir);
}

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
