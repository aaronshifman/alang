//! The file sandbox of MCP eval and debug sessions (F1 spec §4): every path a file builtin
//! gets is resolved canonically, and it must lie under the root (the image's directory).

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
    /// A protected file (the image, its sidecars, its log, an export): refused (Task 5).
    Protected,
    /// A missing intermediate directory: the OS would say NotFound too, so say it without asking.
    NotFound,
    /// A symlink chain longer than [`MAX_HOPS`].
    Loop,
}

/// The most symlinks followed through dangling links, matching Linux's ELOOP limit.
pub const MAX_HOPS: usize = 40;

/// Built once per MCP session; `cwd` is the virtual cwd that the `cwd` builtin returns.
#[derive(Debug)]
pub struct Sandbox {
    root: PathBuf,
    cwd: PathBuf,
    /// Canonical paths of the files no write may touch, and their (dev, inode) when they exist.
    #[allow(dead_code)] // read by check_write from Task 5
    protected: Vec<PathBuf>,
    #[allow(dead_code)] // read by check_write from Task 5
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
        let protected: Vec<PathBuf> = protected.iter().map(|p| canonical_file(p)).collect();
        let protected_ids = protected.iter().filter_map(|p| file_id(p)).collect();
        Ok(Sandbox {
            root,
            cwd,
            protected,
            protected_ids,
        })
    }

    /// A sandbox that refuses every path: its root (and virtual cwd) is a directory that
    /// doesn't exist, so no canonical path lies under it. For when the real root can't be
    /// built (the image's directory vanished).
    pub fn refuse_all() -> Sandbox {
        let root = PathBuf::from("/nonexistent-alang-root");
        Sandbox {
            cwd: root.clone(),
            root,
            protected: Vec::new(),
            protected_ids: Vec::new(),
        }
    }

    /// The canonical root every resolved path lies under.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The canonical virtual cwd (the process cwd if inside the root, else the root).
    pub fn cwd(&self) -> &Path {
        &self.cwd
    }

    /// The canonical path to open for `path` (spec §4.3), or why not. An empty path or one with
    /// NUL comes back unchanged, so the OS fails it exactly as without the sandbox.
    pub fn resolve(&self, path: &str, access: Access) -> Result<PathBuf, Verdict> {
        if path.is_empty() || path.contains('\0') {
            return Ok(PathBuf::from(path));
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
        if !canon.starts_with(&self.root) {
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

    /// Task 5 fills this in.
    fn check_write(&self, _target: &Path) -> Result<(), Verdict> {
        Ok(())
    }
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

fn file_id(p: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(p).ok().map(|m| (m.dev(), m.ino()))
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
        assert_eq!(s.cwd(), canon.as_path());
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
        let s = Sandbox::refuse_all();
        for p in ["/", "/etc/hosts", "x", "../x", ".", "nodir/x"] {
            assert_eq!(s.resolve(p, Access::Read), Err(Verdict::Outside), "{p}");
            assert_eq!(s.resolve(p, Access::Write), Err(Verdict::Outside), "{p}");
        }
        assert_eq!(s.cwd(), Path::new("/nonexistent-alang-root"));
    }

    #[test]
    fn the_virtual_cwd_is_the_process_cwd_only_inside_the_root() {
        let (b, root) = tree("cwd");
        let canon = root.canonicalize().unwrap();
        let s = Sandbox::new(&root, &root.join("sub"), &[]).unwrap();
        assert_eq!(s.cwd(), canon.join("sub").as_path());
        let s = Sandbox::new(&root, &b, &[]).unwrap();
        assert_eq!(s.cwd(), canon.as_path());
    }
}
