//! The file policy at the interpreter level (F1 spec §4, §7).
#![allow(clippy::result_large_err)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use alang_interp::sandbox::Sandbox;
use alang_interp::{Config, EvalOutcome, Evaluated, FsPolicy, eval};
use alang_store::Codebase;

/// A fresh temp dir, removed when dropped (at the end of the test).
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        let d = std::env::temp_dir().join(format!("alang-fsp-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        TempDir(d)
    }
}

impl std::ops::Deref for TempDir {
    type Target = PathBuf;
    fn deref(&self) -> &PathBuf {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn confined(root: &Path) -> Config {
    let s = Sandbox::new(root, root, &[]).unwrap();
    Config {
        fs: FsPolicy::Confined(Arc::new(s)),
        ..Config::default()
    }
}

fn run(src: &str, cfg: &Config) -> Evaluated {
    let cb = Codebase::open_in_memory().unwrap();
    eval(&cb, src, cfg).unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
}

fn e_value(e: &Evaluated) -> &str {
    match &e.outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    }
}

fn outside_note(prim: &str, path: &str, root: &Path) -> String {
    format!(
        "`{prim}` was refused for `{path}`: MCP eval and debug sessions use only files under `{}`",
        root.canonicalize().unwrap().display()
    )
}

#[test]
fn outside_reads_are_refused_with_one_note() {
    let dir = TempDir::new("read");
    std::fs::write(dir.join("in.txt"), "hi").unwrap();
    let e = run(
        "(Pair (read-file \"in.txt\") (read-file \"/etc/hosts\"))",
        &confined(&dir),
    );
    assert_eq!(
        e_value(&e),
        "(Pair (Ok \"hi\") (Err (Other \"not allowed\")))"
    );
    assert_eq!(e.notes.len(), 1);
    assert_eq!(e.notes[0].code, "fs.not_allowed");
    assert_eq!(
        e.notes[0].message,
        outside_note("read-file", "/etc/hosts", &dir)
    );
    assert_eq!(
        e.notes[0].hint.as_deref(),
        Some("start the server with `alang serve --allow-fs` to use other paths")
    );
}

#[test]
fn a_faulting_run_keeps_the_note() {
    let dir = TempDir::new("fault");
    let cb = Codebase::open_in_memory().unwrap();
    let src = "(let ((r (read-file \"/etc/hosts\"))) (panic \"x\"))";
    let ds = eval(&cb, src, &confined(&dir)).unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["eval.panic", "fs.not_allowed"], "{ds:#?}");
    assert_eq!(ds[1].message, outside_note("read-file", "/etc/hosts", &dir));
}

#[test]
fn cwd_is_the_virtual_cwd_and_writes_land_there() {
    let dir = TempDir::new("cwd");
    let canon = dir.canonicalize().unwrap();
    let cfg = confined(&dir);
    let e = run("(cwd)", &cfg);
    assert_eq!(e_value(&e), format!("{:?}", canon.to_str().unwrap()));
    let e = run(
        "(let ((w (write-file \"x\" \"out.txt\")) (a (append-file \"y\" \"out.txt\"))) (Pair w (read-file \"out.txt\")))",
        &cfg,
    );
    assert_eq!(e_value(&e), "(Pair (Ok unit) (Ok \"xy\"))");
    assert!(e.notes.is_empty());
    assert_eq!(std::fs::read_to_string(dir.join("out.txt")).unwrap(), "xy");
}

#[test]
fn every_fs_builtin_is_policed() {
    let dir = TempDir::new("all");
    let parent = dir.parent().unwrap().to_path_buf();
    let marker = format!("alang-fsp-all-escape-{}", std::process::id());
    let escape = format!("../{marker}");
    let calls = [
        format!("(read-file {escape:?})"),
        "(read-file-bytes \"/etc\")".to_string(),
        "(list-dir \"/etc\")".to_string(),
        format!("(file-info {escape:?})"),
        format!("(real-path {escape:?})"),
        format!("(write-file \"t\" {escape:?})"),
        "(append-file \"t\" \"/etc/alang-fsp\")".to_string(),
        format!("(write-file-bytes #x\"00\" {escape:?})"),
    ];
    for c in &calls {
        let e = run(c, &confined(&dir));
        assert_eq!(e_value(&e), "(Err (Other \"not allowed\"))", "{c}");
        assert_eq!(e.notes.len(), 1, "{c}");
        assert_eq!(e.notes[0].code, "fs.not_allowed", "{c}");
    }
    // Several refusals in one run: one note, naming the first.
    let all = calls
        .iter()
        .rev()
        .fold("unit".to_string(), |acc, c| format!("(Pair {c} {acc})"));
    let e = run(&all, &confined(&dir));
    assert_eq!(e.notes.len(), 1);
    assert_eq!(e.notes[0].message, outside_note("read-file", &escape, &dir));
    assert!(
        !parent.join(&marker).exists(),
        "a refused write reached the disk"
    );
}

#[test]
fn the_open_policy_is_unchanged() {
    let e = run("(read-file \"/etc/hosts\")", &Config::default());
    assert!(e_value(&e).starts_with("(Ok "), "{}", e_value(&e));
    assert!(e.notes.is_empty());
}

/// N7a: `real-path` goes through the same check as `file-info`, so neither its input nor the
/// path it resolves to may lie outside the root: either is `(Err (Other "not allowed"))` with
/// the `fs.not_allowed` note, so it can't probe what exists outside. Inside, it is the canonical
/// path, and a missing file is NotFound.
#[cfg(unix)]
#[test]
fn real_path_is_policed_on_its_input_and_its_result() {
    use std::os::unix::fs::symlink;
    let dir = TempDir::new("realpath");
    let root = dir.join("proj");
    std::fs::create_dir_all(root.join("sub")).unwrap();
    std::fs::write(root.join("in.txt"), "in").unwrap();
    std::fs::write(dir.join("secret.txt"), "s").unwrap();
    symlink("in.txt", root.join("in-link")).unwrap();
    // Inside the root, resolving outside it: to a file, a missing file, and a directory.
    symlink(dir.join("secret.txt"), root.join("out")).unwrap();
    symlink(dir.join("missing.txt"), root.join("out-missing")).unwrap();
    symlink(&*dir, root.join("up")).unwrap();
    let canon = root.canonicalize().unwrap();
    let cfg = confined(&root);
    let inside = format!("{:?}", canon.join("in.txt").to_str().unwrap());
    for p in ["in.txt", "in-link", "sub/../in-link", "./sub/../in.txt"] {
        let e = run(&format!("(real-path {p:?})"), &cfg);
        assert_eq!(e_value(&e), format!("(Ok {inside})"), "{p}");
        assert!(e.notes.is_empty(), "{p}");
    }
    let e = run("(real-path \"sub\")", &cfg);
    assert_eq!(
        e_value(&e),
        format!("(Ok {:?})", canon.join("sub").to_str().unwrap())
    );
    let e = run("(real-path \"nope.txt\")", &cfg);
    assert_eq!(e_value(&e), "(Err (NotFound))");
    assert!(e.notes.is_empty());
    let secret = dir.join("secret.txt");
    let secret = secret.to_str().unwrap();
    for p in [
        "/etc/hosts",
        "../secret.txt",
        "../nope.txt",
        secret,
        "out",
        "out-missing",
        "up/secret.txt",
    ] {
        let e = run(&format!("(real-path {p:?})"), &cfg);
        assert_eq!(e_value(&e), "(Err (Other \"not allowed\"))", "{p}");
        assert_eq!(e.notes.len(), 1, "{p}");
        assert_eq!(e.notes[0].code, "fs.not_allowed", "{p}");
        assert_eq!(
            e.notes[0].message,
            outside_note("real-path", p, &root),
            "{p}"
        );
    }
    // `alang serve --allow-fs`: any path, canonical as without a sandbox.
    let open = Config {
        fs: FsPolicy::Confined(Arc::new(Sandbox::protect_only(&root, &[]))),
        ..Config::default()
    };
    let want = format!(
        "(Ok {:?})",
        dir.canonicalize()
            .unwrap()
            .join("secret.txt")
            .to_str()
            .unwrap()
    );
    let out = root.join("out");
    for p in [secret, out.to_str().unwrap()] {
        let e = run(&format!("(real-path {p:?})"), &open);
        assert_eq!(e_value(&e), want, "{p}");
        assert!(e.notes.is_empty(), "{p}");
    }
}
