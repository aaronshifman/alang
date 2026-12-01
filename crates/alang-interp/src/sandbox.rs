//! The file sandbox of MCP eval and debug sessions (F1 spec §4): every path a file builtin
//! gets is resolved canonically, and it must lie under the root (the image's directory). Writes
//! to the codebase's own files (the image, its sidecars, its log, an export) are refused, under
//! `--allow-fs` too (decision Q-3 (a)).

use std::io;
use std::path::{Component, Path, PathBuf};

/// What the builtin does with the path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

/// Why a path was not handed to the OS.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Outside the root: refused (`fs.not_allowed`).
    Outside,
    /// A protected file (the image, its sidecars, its log, an export): refused.
    Protected,
    /// A missing intermediate directory: the OS would say NotFound too, so say it without asking.
    NotFound,
    /// A symlink chain longer than [`MAX_HOPS`].
    Loop,
}

/// The name of the marker file every export (and library bundle) carries; `alang-mcp`'s
/// `tree::MARKER` is this. A directory holding it, and everything below, is protected.
pub const EXPORT_MARKER: &str = ".alang-export";

/// How a sandbox treats paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// Paths must lie under the root; writes must not be protected.
    Confine,
    /// `--allow-fs`: any path, as given; only protected writes are refused.
    ProtectOnly,
    /// Every path is refused (the root couldn't be built).
    RefuseAll,
}

/// The most symlinks followed through dangling links, matching Linux's ELOOP limit.
const MAX_HOPS: usize = 40;

/// Built once per MCP session; `cwd` is the virtual cwd that the `cwd` builtin returns.
#[derive(Debug)]
pub struct Sandbox {
    mode: Mode,
    /// The directory paths are confined to, and that the notes name. Canonical, except for a
    /// `refuse_all` sandbox (whose directory couldn't be canonicalised).
    root: PathBuf,
    cwd: PathBuf,
    /// Canonical paths of the files no write may touch, and their (dev, inode) when they exist.
    protected: Vec<PathBuf>,
    protected_ids: Vec<(u64, u64)>,
}

impl Sandbox {
    /// `root` and `process_cwd` need not be canonical. `protected` lists files (they need not
    /// exist yet: the log, the sidecars).
    pub fn new(root: &Path, process_cwd: &Path, protected: &[PathBuf]) -> io::Result<Sandbox> {
        let root = root.canonicalize()?;
        let cwd = match process_cwd.canonicalize() {
            Ok(c) if c.starts_with(&root) => c,
            _ => root.clone(),
        };
        let (protected, protected_ids) = protection(protected);
        Ok(Sandbox {
            mode: Mode::Confine,
            root,
            cwd,
            protected,
            protected_ids,
        })
    }

    /// The `--allow-fs` sandbox (decision Q-3 (a)): no confinement, so a read, and a write that
    /// isn't protected, get their path back as given and the OS treats it exactly as without a
    /// sandbox (relative paths against the live process cwd, which the `cwd` builtin returns).
    /// `dir` is the image's directory, named by the Protected note's hint.
    pub fn protect_only(dir: &Path, protected: &[PathBuf]) -> Sandbox {
        let root = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        let (protected, protected_ids) = protection(protected);
        Sandbox {
            mode: Mode::ProtectOnly,
            cwd: root.clone(),
            root,
            protected,
            protected_ids,
        }
    }

    /// A sandbox that refuses every path, for when the real one can't be built (the image's
    /// directory `dir` vanished). Its notes and virtual cwd name `dir`.
    pub fn refuse_all(dir: &Path) -> Sandbox {
        Sandbox {
            mode: Mode::RefuseAll,
            root: dir.to_path_buf(),
            cwd: dir.to_path_buf(),
            protected: Vec::new(),
            protected_ids: Vec::new(),
        }
    }

    /// Whether paths are confined to the root (false under `protect_only`).
    pub fn confines(&self) -> bool {
        self.mode != Mode::ProtectOnly
    }

    /// The root every resolved path lies under (under `protect_only`, the image's directory).
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The canonical virtual cwd (the process cwd if inside the root, else the root), or None
    /// under `protect_only`: the `cwd` builtin then returns the process cwd, as without one.
    pub fn cwd(&self) -> Option<&Path> {
        self.confines().then_some(self.cwd.as_path())
    }

    /// The canonical path to open for `path` (spec §4.3), or why not. An empty path or one with
    /// NUL comes back unchanged, so the OS fails it exactly as without the sandbox.
    pub fn resolve(&self, path: &str, access: Access) -> Result<PathBuf, Verdict> {
        if path.is_empty() || path.contains('\0') {
            return Ok(PathBuf::from(path));
        }
        match self.mode {
            Mode::Confine => {}
            Mode::RefuseAll => return Err(Verdict::Outside),
            Mode::ProtectOnly => return self.resolve_unconfined(path, access),
        }
        let mut target = self.resolve_from(self.cwd.join(path), 0)?;
        if access == Access::Write {
            self.check_write(&target)?;
        }
        // Path components drop a trailing `/` or `/.`; keep it so the OS fails `new/` (create)
        // and `file/` (ENOTDIR) with its own error, while an existing directory still works.
        if (path.ends_with('/') || path.ends_with("/."))
            && !target.as_os_str().as_encoded_bytes().ends_with(b"/")
        {
            target.push("");
        }
        Ok(target)
    }

    /// Whether a canonical path the OS gave back (`real-path`'s result, N7a) may be shown: under
    /// the root when confining, anything under `protect_only`, nothing under `refuse_all`.
    pub fn contains(&self, canonical: &Path) -> bool {
        match self.mode {
            Mode::Confine => canonical.starts_with(&self.root),
            Mode::ProtectOnly => true,
            Mode::RefuseAll => false,
        }
    }

    /// `resolve` under `protect_only`: `path` as given, unless it is a protected write. A path
    /// whose canonical form can't be worked out (a missing directory on the way, a loop, no
    /// process cwd) is handed to the OS, which fails it as it would without the sandbox. The
    /// invariant: the protection check is skipped only for a path the OS fails too.
    fn resolve_unconfined(&self, path: &str, access: Access) -> Result<PathBuf, Verdict> {
        if access == Access::Write {
            let abs = match std::env::current_dir() {
                Ok(cwd) => Some(cwd.join(path)),
                Err(_) => Path::new(path).is_absolute().then(|| PathBuf::from(path)),
            };
            if let Some(Ok(target)) = abs.map(|a| self.resolve_from(a, 0)) {
                self.check_write(&target)?;
            }
        }
        Ok(PathBuf::from(path))
    }

    fn resolve_from(&self, abs: PathBuf, hops: usize) -> Result<PathBuf, Verdict> {
        if hops > MAX_HOPS {
            return Err(Verdict::Loop);
        }
        let mut prefix = abs;
        let mut rest: Vec<std::ffi::OsString> = Vec::new();
        let canon = loop {
            match prefix.canonicalize() {
                Ok(c) => break c,
                // Popping on any error, not only NotFound, is needed for ELOOP, and is safe
                // for ENOTDIR/EACCES: containment is still checked afterward (a
                // non-searchable directory then reports NotFound rather than EACCES).
                Err(_) => match (prefix.file_name(), prefix.parent()) {
                    (Some(n), Some(p)) => {
                        rest.push(n.to_os_string());
                        prefix = p.to_path_buf();
                    }
                    // A trailing `..` (`x/..` where `x` is missing, not a directory, or a
                    // dangling link): keep popping, so containment is checked on the longest
                    // existing prefix and a refusal never tells what exists outside the root
                    // (spec §4.3 step 4). Inside, the 2+ components left in `rest` give
                    // NotFound below, as the OS would (`nodir/../x`).
                    (None, Some(p)) => {
                        rest.push("..".into());
                        prefix = p.to_path_buf();
                    }
                    // The filesystem root itself missing; unreachable in practice (`/` always
                    // canonicalises).
                    _ => return Err(Verdict::Outside),
                },
            }
        };
        if self.mode == Mode::Confine && !canon.starts_with(&self.root) {
            return Err(Verdict::Outside);
        }
        rest.reverse();
        match rest.as_slice() {
            [] => Ok(canon),
            [name]
                if Path::new(name)
                    .components()
                    .all(|c| matches!(c, Component::Normal(_))) =>
            {
                let p = canon.join(name);
                match std::fs::read_link(&p) {
                    // A dangling symlink: follow its target (relative to its directory).
                    Ok(t) => self.resolve_from(canon.join(t), hops + 1),
                    Err(_) => Ok(p),
                }
            }
            // Two or more components, or a lone `..` (`file/..`, ENOTDIR from the OS): some
            // directory on the way is missing or is not one.
            _ => Err(Verdict::NotFound),
        }
    }

    /// Refuses a write to canonical `target` if it is a protected file (by path, or by inode
    /// for a hard link), an export marker, or lies in a directory holding one (spec §4.5). The
    /// walk for markers stops at the root under `new`; under `protect_only` it goes up to `/`,
    /// so a marker above the image's directory blocks writes there too.
    ///
    /// A target that doesn't exist yet keeps the case it was given, and on a case-insensitive
    /// filesystem (APFS) `CODE.DB-WAL` opens `code.db-wal`: so file names compare ignoring
    /// ASCII case, whatever the filesystem. (Its directories are canonical, so in their real
    /// case.)
    fn check_write(&self, target: &Path) -> Result<(), Verdict> {
        let name = target.file_name();
        let same = |p: &PathBuf| {
            p == target
                || (p.parent() == target.parent()
                    && p.file_name()
                        .zip(name)
                        .is_some_and(|(a, b)| a.eq_ignore_ascii_case(b)))
        };
        if self.protected.iter().any(same)
            || file_id(target).is_some_and(|id| self.protected_ids.contains(&id))
            || name.is_some_and(|n| n.eq_ignore_ascii_case(EXPORT_MARKER))
        {
            return Err(Verdict::Protected);
        }
        let mut dir = target.parent();
        while let Some(d) = dir {
            if d.join(EXPORT_MARKER).symlink_metadata().is_ok() {
                return Err(Verdict::Protected);
            }
            if self.mode == Mode::Confine && d == self.root {
                break;
            }
            dir = d.parent();
        }
        Ok(())
    }
}

/// The canonical paths of `protected`, and the (dev, inode) of those that exist.
fn protection(protected: &[PathBuf]) -> (Vec<PathBuf>, Vec<(u64, u64)>) {
    let paths: Vec<PathBuf> = protected.iter().map(|p| canonical_file(p)).collect();
    let ids = paths.iter().filter_map(|p| file_id(p)).collect();
    (paths, ids)
}

/// `p` canonical if it exists, else its canonical parent joined with its name.
fn canonical_file(p: &Path) -> PathBuf {
    if let Ok(c) = p.canonicalize() {
        return c;
    }
    match (p.parent(), p.file_name()) {
        (Some(d), Some(n)) => d
            .canonicalize()
            .map(|d| d.join(n))
            .unwrap_or_else(|_| p.to_path_buf()),
        _ => p.to_path_buf(),
    }
}

#[cfg(unix)]
fn file_id(p: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(p).ok().map(|m| (m.dev(), m.ino()))
}

#[cfg(not(unix))]
fn file_id(_: &Path) -> Option<(u64, u64)> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use std::path::{Path, PathBuf};

    /// Removes the temp tree when dropped (at the end of the test).
    struct Guard(PathBuf);

    impl std::ops::Deref for Guard {
        type Target = PathBuf;
        fn deref(&self) -> &PathBuf {
            &self.0
        }
    }

    impl Drop for Guard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn tree(tag: &str) -> (Guard, PathBuf) {
        let base = std::env::temp_dir().join(format!("alang-sbx-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let root = base.join("proj");
        std::fs::create_dir_all(root.join("sub")).unwrap();
        std::fs::write(root.join("a.txt"), "a").unwrap();
        std::fs::write(base.join("secret.txt"), "s").unwrap();
        (Guard(base), root)
    }

    fn sbx(root: &Path) -> Sandbox {
        Sandbox::new(root, root, &[]).unwrap()
    }

    #[test]
    fn relative_paths_join_the_virtual_cwd() {
        let (_b, root) = tree("rel");
        let s = sbx(&root);
        let canon = root.canonicalize().unwrap();
        assert_eq!(s.resolve("a.txt", Access::Read), Ok(canon.join("a.txt")));
        assert_eq!(
            s.resolve("sub/../a.txt", Access::Read),
            Ok(canon.join("a.txt"))
        );
        assert_eq!(s.cwd(), Some(canon.as_path()));
    }

    #[test]
    fn climbing_out_is_refused_whether_or_not_it_exists() {
        let (_b, root) = tree("out");
        let s = sbx(&root);
        assert_eq!(
            s.resolve("../secret.txt", Access::Read),
            Err(Verdict::Outside)
        );
        assert_eq!(
            s.resolve("../nope.txt", Access::Read),
            Err(Verdict::Outside)
        );
        assert_eq!(s.resolve("/etc/hosts", Access::Read), Err(Verdict::Outside));
    }

    #[test]
    fn climbing_out_through_dotdot_does_not_tell_what_exists() {
        let (b, root) = tree("dotdot");
        std::fs::create_dir_all(b.join("there")).unwrap();
        std::fs::write(b.join("file"), "f").unwrap();
        let s = sbx(&root);
        for p in [
            "../missing/../y",
            "../there/../y",
            "../file/../y",
            "../missing/..",
            "../there/..",
            "../missing/../../y",
        ] {
            assert_eq!(s.resolve(p, Access::Read), Err(Verdict::Outside), "{p}");
            assert_eq!(s.resolve(p, Access::Write), Err(Verdict::Outside), "{p}");
        }
    }

    #[test]
    fn symlinks_are_followed_to_their_target() {
        let (b, root) = tree("sym");
        symlink(root.join("a.txt"), root.join("in")).unwrap();
        symlink(b.join("secret.txt"), root.join("out")).unwrap();
        symlink(b.join("missing.txt"), root.join("dangling-out")).unwrap();
        symlink(root.join("new.txt"), root.join("dangling-in")).unwrap();
        let s = sbx(&root);
        let canon = root.canonicalize().unwrap();
        assert_eq!(s.resolve("in", Access::Read), Ok(canon.join("a.txt")));
        assert_eq!(s.resolve("out", Access::Read), Err(Verdict::Outside));
        assert_eq!(
            s.resolve("dangling-out", Access::Write),
            Err(Verdict::Outside)
        );
        assert_eq!(
            s.resolve("dangling-in", Access::Write),
            Ok(canon.join("new.txt"))
        );
    }

    #[test]
    fn dangling_and_linked_escapes_are_refused() {
        let (b, root) = tree("esc");
        symlink("../missing.txt", root.join("climb")).unwrap();
        symlink(&*b, root.join("dirlink")).unwrap();
        symlink("new2.txt", root.join("newrel")).unwrap();
        let s = sbx(&root);
        let canon = root.canonicalize().unwrap();
        assert_eq!(s.resolve("climb", Access::Write), Err(Verdict::Outside));
        assert_eq!(
            s.resolve("dirlink/new.txt", Access::Write),
            Err(Verdict::Outside)
        );
        assert_eq!(
            s.resolve("newrel", Access::Write),
            Ok(canon.join("new2.txt"))
        );
    }

    #[test]
    fn a_root_reached_through_a_symlink_is_canonical() {
        let (b, root) = tree("rootlink");
        let link = b.join("rootlink");
        symlink(&root, &link).unwrap();
        let s = Sandbox::new(&link, &link, &[]).unwrap();
        let canon = root.canonicalize().unwrap();
        assert_eq!(s.resolve("a.txt", Access::Read), Ok(canon.join("a.txt")));
        assert_eq!(
            s.resolve("../secret.txt", Access::Read),
            Err(Verdict::Outside)
        );
    }

    #[test]
    fn a_trailing_slash_is_kept() {
        let (_b, root) = tree("slash");
        let s = sbx(&root);
        let p = s.resolve("new/", Access::Write).unwrap();
        assert!(p.to_str().unwrap().ends_with('/'));
        assert!(std::fs::File::create(&p).is_err());
        let p = s.resolve("a.txt/", Access::Read).unwrap();
        assert!(p.to_str().unwrap().ends_with('/'));
        assert!(std::fs::read(&p).is_err());
        let p = s.resolve("a.txt/.", Access::Read).unwrap();
        assert!(std::fs::read(&p).is_err());
        let p = s.resolve("sub/", Access::Read).unwrap();
        assert!(std::fs::read_dir(&p).is_ok());
        let p = s.resolve("sub/.", Access::Read).unwrap();
        assert!(std::fs::read_dir(&p).is_ok());
    }

    #[test]
    fn contains_is_the_root_on_a_segment_boundary() {
        let (b, root) = tree("contains");
        let s = sbx(&root);
        let canon = root.canonicalize().unwrap();
        assert!(s.contains(&canon));
        assert!(s.contains(&canon.join("sub/a.txt")));
        assert!(!s.contains(&b.canonicalize().unwrap().join("secret.txt")));
        assert!(!s.contains(Path::new(&format!("{}x", canon.display()))));
        assert!(Sandbox::protect_only(&root, &[]).contains(Path::new("/etc/hosts")));
        assert!(!Sandbox::refuse_all(&root).contains(&canon));
    }

    #[test]
    fn a_symlink_loop_is_a_loop() {
        let (_b, root) = tree("loop");
        symlink(root.join("y"), root.join("x")).unwrap();
        symlink(root.join("x"), root.join("y")).unwrap();
        let s = sbx(&root);
        assert_eq!(s.resolve("x", Access::Read), Err(Verdict::Loop));
    }

    #[test]
    fn a_missing_directory_is_not_found() {
        let (_b, root) = tree("missing");
        let s = sbx(&root);
        assert_eq!(
            s.resolve("nodir/x.txt", Access::Write),
            Err(Verdict::NotFound)
        );
        assert_eq!(
            s.resolve("nodir/../a.txt", Access::Read),
            Err(Verdict::NotFound)
        );
        assert_eq!(s.resolve("nodir/..", Access::Read), Err(Verdict::NotFound));
        assert_eq!(
            s.resolve("new.txt", Access::Write)
                .map(|p| p.ends_with("new.txt")),
            Ok(true)
        );
    }

    #[test]
    fn empty_and_nul_paths_pass_through() {
        let (_b, root) = tree("pass");
        let s = sbx(&root);
        assert_eq!(s.resolve("", Access::Read), Ok(PathBuf::from("")));
        assert_eq!(s.resolve("a\0b", Access::Read), Ok(PathBuf::from("a\0b")));
    }

    #[test]
    fn refuse_all_refuses_everything() {
        let (_b, root) = tree("refuse");
        let s = Sandbox::refuse_all(&root);
        for p in [
            "/",
            "/etc/hosts",
            "x",
            "../x",
            ".",
            "nodir/x",
            "a.txt",
            "sub",
        ] {
            assert_eq!(s.resolve(p, Access::Read), Err(Verdict::Outside), "{p}");
            assert_eq!(s.resolve(p, Access::Write), Err(Verdict::Outside), "{p}");
        }
        assert_eq!(s.cwd(), Some(root.as_path()));
        assert_eq!(s.root(), root.as_path());
    }

    #[test]
    fn the_virtual_cwd_is_the_process_cwd_only_inside_the_root() {
        let (b, root) = tree("cwd");
        let canon = root.canonicalize().unwrap();
        let s = Sandbox::new(&root, &root.join("sub"), &[]).unwrap();
        assert_eq!(s.cwd(), Some(canon.join("sub").as_path()));
        let s = Sandbox::new(&root, &b, &[]).unwrap();
        assert_eq!(s.cwd(), Some(canon.as_path()));
    }

    /// The image `app.alang` with its `-wal` (not yet created) and log, protected in `root`.
    fn image(root: &Path) -> Vec<PathBuf> {
        std::fs::write(root.join("app.alang"), "db").unwrap();
        vec![
            root.join("app.alang"),
            root.join("app.alang-wal"),
            root.join("app.alang.interactions.jsonl"),
        ]
    }

    #[test]
    fn protected_files_refuse_writes_not_reads() {
        let (_b, root) = tree("prot");
        let prot = image(&root);
        std::fs::hard_link(root.join("app.alang"), root.join("alias")).unwrap();
        let s = Sandbox::new(&root, &root, &prot).unwrap();
        assert!(s.resolve("app.alang", Access::Read).is_ok());
        assert!(s.resolve("alias", Access::Read).is_ok());
        for p in [
            "app.alang",
            "app.alang-wal",
            "app.alang.interactions.jsonl",
            "alias",
            "sub/../app.alang",
        ] {
            assert_eq!(s.resolve(p, Access::Write), Err(Verdict::Protected), "{p}");
        }
        assert!(s.resolve("app.alang-shm", Access::Write).is_ok());
    }

    #[test]
    fn protected_names_match_ignoring_case() {
        let (_b, root) = tree("protcase");
        let prot = image(&root);
        let s = Sandbox::new(&root, &root, &prot).unwrap();
        for p in [
            "APP.ALANG-WAL",
            "App.Alang",
            "app.alang.INTERACTIONS.jsonl",
            "sub/.ALANG-EXPORT",
            ".Alang-Export",
        ] {
            assert_eq!(s.resolve(p, Access::Write), Err(Verdict::Protected), "{p}");
        }
        assert!(s.resolve("sub/APP.ALANG-WAL", Access::Write).is_ok());
    }

    #[test]
    fn symlinks_to_protected_files_are_protected() {
        let (_b, root) = tree("protlink");
        let prot = image(&root);
        symlink("app.alang", root.join("l")).unwrap();
        // Dangling: the `-wal` doesn't exist yet.
        symlink("app.alang-wal", root.join("w")).unwrap();
        let s = Sandbox::new(&root, &root, &prot).unwrap();
        assert!(s.resolve("l", Access::Read).is_ok());
        assert_eq!(s.resolve("l", Access::Write), Err(Verdict::Protected));
        assert_eq!(s.resolve("w", Access::Write), Err(Verdict::Protected));
    }

    #[test]
    fn export_directories_and_markers_are_protected() {
        let (_b, root) = tree("exp");
        std::fs::create_dir_all(root.join("src/terms")).unwrap();
        std::fs::write(root.join("src").join(EXPORT_MARKER), "alang-export 2\n").unwrap();
        let s = sbx(&root);
        assert_eq!(
            s.resolve("src/locks.txt", Access::Write),
            Err(Verdict::Protected)
        );
        assert_eq!(
            s.resolve("src/terms/x.al", Access::Write),
            Err(Verdict::Protected)
        );
        assert!(s.resolve("src/terms/x.al", Access::Read).is_ok());
        assert_eq!(
            s.resolve("sub/.alang-export", Access::Write),
            Err(Verdict::Protected)
        );
        assert!(s.resolve("sub/x.txt", Access::Write).is_ok());
    }

    #[test]
    fn protect_only_lifts_the_confinement_but_not_the_protection() {
        let (b, root) = tree("ponly");
        let prot = image(&root);
        std::fs::create_dir_all(b.join("exp")).unwrap();
        std::fs::write(b.join("exp").join(EXPORT_MARKER), "alang-export 2\n").unwrap();
        let s = Sandbox::protect_only(&root, &prot);
        assert_eq!(s.cwd(), None);
        assert_eq!(s.root(), root.canonicalize().unwrap().as_path());
        // Reads, and unprotected writes, come back as given: the OS sees what it would without
        // the sandbox (relative paths, missing directories, trailing slashes).
        for p in ["/etc/hosts", "../secret.txt", "x", "nodir/x", "new/"] {
            assert_eq!(s.resolve(p, Access::Read), Ok(PathBuf::from(p)), "{p}");
        }
        let out = b.join("out.txt");
        let out = out.to_str().unwrap();
        for p in [out, "nodir/x", "new/"] {
            assert_eq!(s.resolve(p, Access::Write), Ok(PathBuf::from(p)), "{p}");
        }
        let img = root.join("app.alang");
        assert_eq!(
            s.resolve(img.to_str().unwrap(), Access::Write),
            Err(Verdict::Protected)
        );
        let wal = root.join("app.alang-wal");
        assert_eq!(
            s.resolve(wal.to_str().unwrap(), Access::Write),
            Err(Verdict::Protected)
        );
        // An export outside the image's directory is protected too.
        let exp = b.join("exp/x.al");
        assert_eq!(
            s.resolve(exp.to_str().unwrap(), Access::Write),
            Err(Verdict::Protected)
        );
    }
}
