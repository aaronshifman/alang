#![allow(clippy::result_large_err)]
//! N7a: native `real-path` (realpath(3)) against the interpreter (std::fs::canonicalize), under
//! 1, 2 and 8 workers with the leak check: a plain file, a directory, symlinks (to a file,
//! dangling, in a loop), `.` and `..`, a relative path, a missing file, a path through a regular
//! file, the empty path and a NUL.

mod support;
use support::*;

#[cfg(unix)]
#[test]
fn real_path_matches_the_interpreter() {
    use std::os::unix::fs::symlink;
    if !have_clang() {
        return;
    }
    let guard =
        TempDir(std::env::temp_dir().join(format!("alang-realpath-{}", std::process::id())));
    let d = &guard.0;
    let _ = std::fs::remove_dir_all(d);
    std::fs::create_dir_all(d.join("sub")).unwrap();
    std::fs::write(d.join("f.txt"), "f").unwrap();
    symlink("f.txt", d.join("link")).unwrap();
    symlink(d.join("sub"), d.join("dirlink")).unwrap();
    symlink("missing.txt", d.join("dangling")).unwrap();
    symlink("loop-b", d.join("loop-a")).unwrap();
    symlink("loop-a", d.join("loop-b")).unwrap();
    let canon = d.canonicalize().unwrap();
    let at = |rel: &str| d.join(rel).to_str().unwrap().to_string();
    let ok = |rel: &str| {
        let p = if rel.is_empty() {
            canon.clone()
        } else {
            canon.join(rel)
        };
        format!("(Ok {:?})", p.to_str().unwrap())
    };
    let enotdir = std::io::Error::from_raw_os_error(ENOTDIR).to_string();
    let eloop = std::fs::canonicalize(d.join("loop-a"))
        .unwrap_err()
        .to_string();
    let cargo = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("Cargo.toml")
        .canonicalize()
        .unwrap();
    let cases: Vec<(String, String)> = vec![
        (format!("{:?}", at("f.txt")), ok("f.txt")),
        (format!("{:?}", at("sub")), ok("sub")),
        (format!("{:?}", at("link")), ok("f.txt")),
        (format!("{:?}", at("dirlink/../f.txt")), ok("f.txt")),
        (format!("{:?}", at("sub/../f.txt")), ok("f.txt")),
        (format!("{:?}", at("./sub/./..")), ok("")),
        (format!("{:?}", at("dangling")), "(Err (NotFound))".into()),
        (format!("{:?}", at("nope.txt")), "(Err (NotFound))".into()),
        (
            format!("{:?}", at("f.txt/x")),
            format!("(Err (Other {enotdir:?}))"),
        ),
        (
            format!("{:?}", at("loop-a")),
            format!("(Err (Other {eloop:?}))"),
        ),
        // Both run with the crate directory as their working directory.
        (
            "\"Cargo.toml\"".into(),
            format!("(Ok {:?})", cargo.to_str().unwrap()),
        ),
        ("\"\"".into(), "(Err (NotFound))".into()),
        (
            "(string-append \"a\" (char->string (int->char 0)))".into(),
            "(Err (Other \"file name contained an unexpected NUL byte\"))".into(),
        ),
    ];
    let binds: String = cases
        .iter()
        .enumerate()
        .map(|(i, (p, _))| format!("(b{i} (println (show (real-path {p}))))"))
        .collect::<Vec<_>>()
        .join(" ");
    let out = agrees(&format!("(def main (fn () (let ({binds}) unit)))"));
    let want: String = cases.iter().map(|(_, w)| format!("{w}\n")).collect();
    assert_eq!(out, want);
}

/// A temporary directory, removed when dropped, so a failing assertion doesn't leave it behind.
#[cfg(unix)]
struct TempDir(std::path::PathBuf);

#[cfg(unix)]
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// ENOTDIR, the same number on Linux and macOS.
const ENOTDIR: i32 = 20;
