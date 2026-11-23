#![allow(clippy::result_large_err)]
//! The clang driver. One test, because it sets `ALANG_CLANG` for the whole process.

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

    // Invalid IR: clang's own error comes back as build.link_failed, and no build dir is left.
    let d = compile("this is not LLVM IR", &dir.join("p")).unwrap_err();
    assert_eq!(d.code, "build.link_failed");
    assert!(
        d.message.contains("this is not LLVM IR") || d.message.contains("error"),
        "{d:?}"
    );
    assert!(d.hint.is_some());
    assert_eq!(leftovers(), Vec::<std::path::PathBuf>::new());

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

    // An ALANG_CLANG that is not a file means no clang, not a fallback to PATH.
    unsafe { std::env::set_var("ALANG_CLANG", dir.join("missing")) };
    assert_eq!(find_clang(), None);
    assert_eq!(
        compile("", &dir.join("p")).unwrap_err().code,
        "build.no_clang"
    );

    unsafe { std::env::remove_var("ALANG_CLANG") };
    assert_eq!(find_clang(), Some(clang));
    let _ = std::fs::remove_dir_all(&dir);
}
