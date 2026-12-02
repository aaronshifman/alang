#![allow(clippy::result_large_err)]
//! The clang driver. One test, because it sets `ALANG_CLANG` for the whole process (the TLS
//! archive's tests are in tls_archive.rs).

use alang_llvm::*;

/// Build directories this process left in the temp dir.
fn leftovers() -> Vec<std::path::PathBuf> {
    let prefix = format!("alang-build-{}-", std::process::id());
    #[allow(clippy::disallowed_methods)] // where `compile`'s BuildDir goes, not a scratch dir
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
    let tmp = tempfile::Builder::new()
        .prefix("alang-driver-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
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
    assert_eq!(find_clang(), Some(clang));

    // A program without TLS links no archive (N6 plan A10): it stays small. Built while the
    // cache is still the test's own.
    let mut cb = alang_store::Codebase::open_in_memory().unwrap();
    cb.define("(def main (fn () (println \"hello\")))").unwrap();
    let hello = dir.join("hello");
    let built = build(&cb, "main", &hello).unwrap_or_else(|ds| panic!("{ds:#?}"));
    assert!(built.ll.contains("declare i64 @rt_p_tls_connect("));
    let size = std::fs::metadata(&hello).unwrap().len();
    // Linux links statically (glibc): about 1.2 MB.
    let small = if cfg!(target_os = "linux") {
        1_600_000
    } else {
        1_000_000
    };
    assert!(size < small, "hello world is {size} bytes");

    unsafe { std::env::remove_var("XDG_CACHE_HOME") };
}
