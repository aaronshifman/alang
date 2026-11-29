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

/// The most symlinks followed through dangling links, as the OS's ELOOP limit.
pub const MAX_HOPS: usize = 40;

#[derive(Debug)]
pub struct Sandbox {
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
        let protected: Vec<PathBuf> = protected.iter().map(|p| canonical_file(p)).collect();
        let protected_ids = protected.iter().filter_map(|p| file_id(p)).collect();
        Ok(Sandbox {
            root,
            cwd,
            protected,
            protected_ids,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn cwd(&self) -> &Path {
        &self.cwd
    }

    /// The canonical path to open for `path` (spec §4.3), or why not. An empty path or one with
    /// NUL comes back unchanged, so the OS fails it exactly as without the sandbox.
    pub fn resolve(&self, path: &str, access: Access) -> Result<PathBuf, Verdict> {
        if path.is_empty() || path.contains('\0') {
            return Ok(PathBuf::from(path));
        }
        let target = self.resolve_from(self.cwd.join(path), 0)?;
        if access == Access::Write {
            self.check_write(&target)?;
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
                Err(_) => match (prefix.file_name(), prefix.parent()) {
                    (Some(n), Some(p)) => {
                        rest.push(n.to_os_string());
                        prefix = p.to_path_buf();
                    }
                    // A missing directory followed by `..` (`nodir/../x`): the OS says NotFound.
                    (None, Some(_)) => return Err(Verdict::NotFound),
                    // The filesystem root itself missing.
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
            _ => Err(Verdict::NotFound),
        }
    }

    /// Task 5 fills this in.
    fn check_write(&self, _target: &Path) -> Result<(), Verdict> {
        // Reference the protected set so it is not dead code until Task 5 uses it.
        let _ = (&self.protected, &self.protected_ids);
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

    fn tree(tag: &str) -> (PathBuf, PathBuf) {
        let base = std::env::temp_dir().join(format!("alang-sbx-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let root = base.join("proj");
        std::fs::create_dir_all(root.join("sub")).unwrap();
        std::fs::write(root.join("a.txt"), "a").unwrap();
        std::fs::write(base.join("secret.txt"), "s").unwrap();
        (base, root)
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
    fn the_virtual_cwd_is_the_process_cwd_only_inside_the_root() {
        let (b, root) = tree("cwd");
        let canon = root.canonicalize().unwrap();
        let s = Sandbox::new(&root, &root.join("sub"), &[]).unwrap();
        assert_eq!(s.cwd(), canon.join("sub").as_path());
        let s = Sandbox::new(&root, &b, &[]).unwrap();
        assert_eq!(s.cwd(), canon.as_path());
    }
}
