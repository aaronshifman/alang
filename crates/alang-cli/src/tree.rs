//! Codebases as text trees, for git: one canonical source file per name (`alang export` /
//! `alang import`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use alang_store::{Kind, Source};
use alang_syntax::{Diagnostic, Form, TopLevel, parse_forms};

/// The marker file that identifies an export directory, and its contents (format version 1).
pub const MARKER: &str = ".alang-export";
pub const MARKER_TEXT: &str = "alang-export 1\n";

fn kind_dir(kind: Kind) -> &'static str {
    match kind {
        Kind::Data => "types",
        Kind::Term => "terms",
        Kind::Spec => "specs",
        Kind::Law => "laws",
    }
}

fn io(code: &str, what: &str, p: &Path, e: std::io::Error) -> Diagnostic {
    Diagnostic::new(code, format!("cannot {what} `{}`: {e}", p.display()))
}

/// The file extension of an exported source file.
const EXT: &str = ".al";

fn encode_component(s: &str) -> String {
    let mut out = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn decode_component(s: &str) -> Result<String, String> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hex = s
                .get(i + 1..i + 3)
                .ok_or_else(|| format!("truncated escape in `{s}`"))?;
            let b = u8::from_str_radix(hex, 16).map_err(|_| format!("bad escape in `{s}`"))?;
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).map_err(|_| format!("`{s}` does not decode to UTF-8"))
}

/// The path components (relative to its kind directory: `types/`, `terms/`, `specs/` or `laws/`) for `name`.
pub fn name_to_rel(name: &str) -> Vec<String> {
    let mut parts: Vec<String> = if name.split('.').all(|s| !s.is_empty()) {
        name.split('.').map(encode_component).collect()
    } else {
        vec![encode_component(name)]
    };
    if let Some(last) = parts.last_mut() {
        last.push_str(EXT);
    }
    parts
}

/// The name for a relative path, which must be exactly `name_to_rel` of that name.
pub fn rel_to_name(parts: &[&str]) -> Result<String, String> {
    let shown = parts.join("/");
    let Some((last, dirs)) = parts.split_last() else {
        return Err("empty path".into());
    };
    let Some(stem) = last.strip_suffix(EXT) else {
        return Err(format!("`{shown}` does not end in `{EXT}`"));
    };
    let mut segments = Vec::new();
    for c in dirs.iter().copied().chain([stem]) {
        segments.push(decode_component(c)?);
    }
    let name = segments.join(".");
    if name.is_empty() || name_to_rel(&name) != parts {
        return Err(format!("`{shown}` is not the canonical path of a name"));
    }
    Ok(name)
}

/// Rejects names whose paths would collide on a case-insensitive filesystem.
fn check_collisions(sources: &[Source]) -> Result<(), Vec<Diagnostic>> {
    let mut seen: HashMap<(Kind, String), &str> = HashMap::new();
    let mut errs = Vec::new();
    for s in sources {
        let key = (s.kind, name_to_rel(&s.name).join("/").to_ascii_lowercase());
        if let Some(other) = seen.insert(key, &s.name) {
            errs.push(
                Diagnostic::new(
                    "export.path_collision",
                    format!(
                        "`{other}` and `{}` differ only by case, so their files would collide",
                        s.name
                    ),
                )
                .hint("rename one of them"),
            );
        }
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// `dir` must be missing, empty, or a previous export with nothing else in it.
fn check_target(dir: &Path) -> Result<(), Diagnostic> {
    let not_export = |why: &str| {
        Diagnostic::new(
            "export.not_export_dir",
            format!("`{}` {why}, so export will not replace it", dir.display()),
        )
        .hint("export into a missing or empty directory, such as `src/` inside the repository")
    };
    if !dir.exists() {
        return Ok(());
    }
    if !dir.is_dir() {
        return Err(not_export("is not a directory"));
    }
    let mut names = Vec::new();
    for e in std::fs::read_dir(dir).map_err(|e| io("export.io", "read", dir, e))? {
        let e = e.map_err(|e| io("export.io", "read", dir, e))?;
        names.push(e.file_name().to_string_lossy().into_owned());
    }
    if names.is_empty() {
        return Ok(());
    }
    if !names.iter().any(|n| n == MARKER) {
        return Err(not_export(&format!("is not empty and has no `{MARKER}`")));
    }
    if let Some(n) = names.iter().find(|n| {
        n.as_str() != MARKER
            && n.as_str() != ".DS_Store"
            && !Kind::ALL.iter().any(|k| kind_dir(*k) == n.as_str())
    }) {
        return Err(not_export(&format!("also holds `{n}`")));
    }
    Ok(())
}

fn write_into(sources: &[Source], tmp: &Path) -> Result<(), Diagnostic> {
    let write = |p: &Path, text: &str| -> Result<(), Diagnostic> {
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| io("export.io", "create", parent, e))?;
        }
        std::fs::write(p, text).map_err(|e| io("export.io", "write", p, e))
    };
    write(&tmp.join(MARKER), MARKER_TEXT)?;
    for s in sources {
        let mut p = tmp.join(kind_dir(s.kind));
        p.extend(name_to_rel(&s.name));
        write(&p, &format!("{}\n", s.source))?;
    }
    Ok(())
}

/// Writes `sources` as a tree under `dir`, replacing a previous export there.
pub fn write_tree(sources: &[Source], dir: &Path) -> Result<(), Vec<Diagnostic>> {
    check_collisions(sources)?;
    check_target(dir).map_err(|d| vec![d])?;
    let dir = std::path::absolute(dir).map_err(|e| vec![io("export.io", "resolve", dir, e)])?;
    let Some(base) = dir.file_name() else {
        return Err(vec![Diagnostic::new(
            "export.not_export_dir",
            format!("`{}` has no directory name", dir.display()),
        )]);
    };
    let tmp: PathBuf = dir.with_file_name(format!(
        "{}.tmp-{}",
        base.to_string_lossy(),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let result = write_into(sources, &tmp).and_then(|()| {
        if dir.exists() {
            std::fs::remove_dir_all(&dir).map_err(|e| io("export.io", "remove", &dir, e))?;
        }
        std::fs::rename(&tmp, &dir).map_err(|e| io("export.io", "rename into", &dir, e))
    });
    if let Err(d) = result {
        let _ = std::fs::remove_dir_all(&tmp);
        return Err(vec![d]);
    }
    Ok(())
}

/// Appends every visible regular file under `dir` to `out`, as path components relative to the
/// kind directory. Hidden entries (names starting with `.`) are skipped.
fn walk(
    dir: &Path,
    prefix: &mut Vec<String>,
    out: &mut Vec<(Vec<String>, PathBuf)>,
    errs: &mut Vec<Diagnostic>,
) {
    let entries = match std::fs::read_dir(dir) {
        Ok(rd) => rd,
        Err(e) => return errs.push(io("import.io", "read", dir, e)),
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let name = e.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') {
            continue;
        }
        let path = e.path();
        let meta = match std::fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(err) => {
                errs.push(io("import.io", "read", &path, err));
                continue;
            }
        };
        prefix.push(name);
        if meta.is_dir() {
            walk(&path, prefix, out, errs);
        } else if meta.is_file() {
            out.push((prefix.clone(), path));
        } else {
            errs.push(Diagnostic::new(
                "import.bad_path",
                format!("`{}` is not a regular file or directory", path.display()),
            ));
        }
        prefix.pop();
    }
}

/// Checks one file's text: exactly one form, of `kind`, named `name`.
fn check_file(kind: Kind, name: &str, shown: &str, text: &str) -> Result<(), Vec<Diagnostic>> {
    let forms = parse_forms(text).map_err(|ds| {
        ds.into_iter()
            .map(|mut d| {
                d.message = format!("in `{shown}`: {}", d.message);
                d
            })
            .collect::<Vec<_>>()
    })?;
    let ok = match forms.as_slice() {
        [f] => {
            let k = match f {
                Form::Top(TopLevel::Data(_)) => Kind::Data,
                Form::Top(TopLevel::Def(_)) => Kind::Term,
                Form::Spec(_) => Kind::Spec,
                Form::Law(_) => Kind::Law,
            };
            k == kind && f.name() == name
        }
        _ => false,
    };
    if ok {
        return Ok(());
    }
    let form = match kind {
        Kind::Data => "data",
        Kind::Term => "def",
        Kind::Spec => "spec",
        Kind::Law => "law",
    };
    Err(vec![Diagnostic::new(
        "import.name_mismatch",
        format!("`{shown}` must hold exactly one `{form}` form named `{name}`"),
    )])
}

/// Reads and checks an export tree, returning its sources sorted by (kind, name).
pub fn read_tree(dir: &Path) -> Result<Vec<Source>, Vec<Diagnostic>> {
    let marker = dir.join(MARKER);
    match std::fs::read_to_string(&marker) {
        Ok(t) if t == MARKER_TEXT => {}
        _ => {
            return Err(vec![
                Diagnostic::new(
                    "import.not_export_dir",
                    format!(
                        "`{}` has no `{MARKER}` file of a supported version",
                        dir.display()
                    ),
                )
                .hint("import a directory written by `alang export`"),
            ]);
        }
    }
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for kind in Kind::ALL {
        let root = dir.join(kind_dir(kind));
        if !root.exists() {
            continue;
        }
        let mut files = Vec::new();
        walk(&root, &mut Vec::new(), &mut files, &mut errs);
        for (parts, path) in files {
            let shown = format!("{}/{}", kind_dir(kind), parts.join("/"));
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            let name = match rel_to_name(&refs) {
                Ok(n) => n,
                Err(why) => {
                    errs.push(Diagnostic::new(
                        "import.bad_path",
                        format!("`{shown}`: {why}"),
                    ));
                    continue;
                }
            };
            let text = match std::fs::read_to_string(&path) {
                Ok(t) => t,
                Err(e) => {
                    errs.push(io("import.io", "read", &path, e));
                    continue;
                }
            };
            match check_file(kind, &name, &shown, &text) {
                Ok(()) => out.push(Source {
                    kind,
                    name,
                    source: text,
                }),
                Err(ds) => errs.extend(ds),
            }
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    out.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    Ok(out)
}

/// Creates a codebase at `path` holding `sources`, defined as one batch. The work runs on a
/// thread with the worker's large stack, and the codebase is closed before this returns.
pub fn define_into(
    path: &Path,
    sources: Vec<Source>,
) -> Result<Vec<alang_store::Item>, Vec<Diagnostic>> {
    let path = path.to_path_buf();
    let text: String = sources.iter().map(|s| format!("{}\n", s.source)).collect();
    std::thread::Builder::new()
        .name("alang-import".into())
        .stack_size(alang_mcp::worker::STACK)
        .spawn(move || {
            let mut cb = alang_store::Codebase::open(&path).map_err(|d| vec![d])?;
            Ok(cb.define(&text)?.items)
        })
        .map_err(|e| {
            vec![Diagnostic::new(
                "internal",
                format!("cannot start a thread: {e}"),
            )]
        })?
        .join()
        .unwrap_or_else(|_| {
            Err(vec![Diagnostic::new(
                "internal",
                "the import thread panicked",
            )])
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rel(name: &str) -> String {
        name_to_rel(name).join("/")
    }

    #[test]
    fn names_map_to_paths() {
        assert_eq!(rel("main"), "main.al");
        assert_eq!(rel("list.length"), "list/length.al");
        assert_eq!(rel("to-list"), "to-list.al");
        assert_eq!(rel("<="), "%3C%3D.al");
        assert_eq!(rel("a..b"), "a%2E%2Eb.al");
        assert_eq!(rel("."), "%2E.al");
        assert_eq!(rel("100%"), "100%25.al");
        assert_eq!(rel("é"), "%C3%A9.al");
        assert_eq!(rel("List"), "List.al");
    }

    #[test]
    fn paths_map_back_to_names() {
        for name in [
            "main",
            "list.length",
            "to-list",
            "<=",
            "a..b",
            ".",
            "100%",
            "é",
            "List",
        ] {
            let parts = name_to_rel(name);
            let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
            assert_eq!(rel_to_name(&parts).as_deref(), Ok(name), "{name}");
        }
    }

    #[test]
    fn non_canonical_paths_are_rejected() {
        for parts in [
            &["main"][..],    // no .al
            &["a%2Eb.al"],    // should have been a/b.al
            &["%6Dain.al"],   // `m` needn't be encoded
            &["%3c.al"],      // lowercase hex
            &["%3.al"],       // truncated escape
            &["%FF.al"],      // not UTF-8
            &["a", "%2E.al"], // a dotted segment under a directory
            &[".al"],         // empty name
        ] {
            assert!(rel_to_name(parts).is_err(), "{parts:?}");
        }
    }

    fn temp(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("alang-tree-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn src(kind: Kind, name: &str, source: &str) -> Source {
        Source {
            kind,
            name: name.into(),
            source: source.into(),
        }
    }

    #[test]
    fn write_tree_lays_out_files_and_replaces_old_exports() {
        let root = temp("write");
        let dir = root.join("src");
        let first = vec![
            src(Kind::Data, "Box", "(data (Box a) (MkBox a))"),
            src(Kind::Term, "list.length", "(def list.length 0)"),
            src(Kind::Term, "old", "(def old 1)"),
        ];
        write_tree(&first, &dir).unwrap();
        let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap();
        assert_eq!(read(MARKER), MARKER_TEXT);
        assert_eq!(read("types/Box.al"), "(data (Box a) (MkBox a))\n");
        assert_eq!(read("terms/list/length.al"), "(def list.length 0)\n");
        // A second export replaces the tree: `old` disappears.
        write_tree(&first[..2], &dir).unwrap();
        assert!(!dir.join("terms/old.al").exists());
        assert!(dir.join("terms/list/length.al").exists());
        assert!(
            !root
                .join(format!("src.tmp-{}", std::process::id()))
                .exists()
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn write_tree_refuses_foreign_dirs_and_collisions() {
        let root = temp("refuse");
        // A non-empty directory without the marker.
        let dir = root.join("repo");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("README"), "hi").unwrap();
        let one = vec![src(Kind::Term, "f", "(def f 1)")];
        assert_eq!(
            write_tree(&one, &dir).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // An export directory that also holds something else.
        let dir = root.join("mixed");
        write_tree(&one, &dir).unwrap();
        std::fs::create_dir_all(dir.join(".git")).unwrap();
        assert_eq!(
            write_tree(&one, &dir).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // Names that differ only by case.
        let two = vec![
            src(Kind::Term, "fooBar", "(def fooBar 1)"),
            src(Kind::Term, "foobar", "(def foobar 2)"),
        ];
        let d = write_tree(&two, &root.join("case")).unwrap_err();
        assert_eq!(d[0].code, "export.path_collision");
        assert!(d[0].message.contains("fooBar") && d[0].message.contains("foobar"));
        assert!(!root.join("case").exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn read_tree_round_trips_write_tree() {
        let root = temp("read");
        let dir = root.join("src");
        let sources = vec![
            src(Kind::Data, "Box", "(data (Box a) (MkBox a))"),
            src(Kind::Term, "<=", "(def <= 1)"),
            src(Kind::Term, "list.length", "(def list.length 0)"),
        ];
        write_tree(&sources, &dir).unwrap();
        std::fs::write(dir.join("terms/.DS_Store"), "junk").unwrap();
        let back = read_tree(&dir).unwrap();
        let keys: Vec<(Kind, &str)> = back.iter().map(|s| (s.kind, s.name.as_str())).collect();
        assert_eq!(
            keys,
            vec![
                (Kind::Data, "Box"),
                (Kind::Term, "<="),
                (Kind::Term, "list.length")
            ]
        );
        assert_eq!(back[2].source, "(def list.length 0)\n");
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn read_tree_reports_every_bad_file() {
        let root = temp("bad");
        // No marker.
        assert_eq!(
            read_tree(&root).unwrap_err()[0].code,
            "import.not_export_dir"
        );
        let dir = root.join("src");
        write_tree(&[src(Kind::Term, "f", "(def f 1)")], &dir).unwrap();
        std::fs::write(dir.join("terms/notes.txt"), "x").unwrap(); // not .al
        std::fs::write(dir.join("terms/g.al"), "(def h 1)").unwrap(); // wrong name
        std::fs::write(dir.join("terms/two.al"), "(def two 1) (def two2 2)").unwrap(); // two forms
        std::fs::create_dir_all(dir.join("types")).unwrap();
        std::fs::write(dir.join("types/T.al"), "(def x 1)").unwrap(); // a def under types/
        std::fs::write(dir.join("terms/p.al"), "(def p").unwrap(); // parse error
        let codes: Vec<String> = read_tree(&dir)
            .unwrap_err()
            .into_iter()
            .map(|d| d.code)
            .collect();
        assert_eq!(
            codes.iter().filter(|c| *c == "import.bad_path").count(),
            1,
            "{codes:?}"
        );
        assert_eq!(
            codes
                .iter()
                .filter(|c| *c == "import.name_mismatch")
                .count(),
            3,
            "{codes:?}"
        );
        assert!(codes.iter().any(|c| c.starts_with("parse.")), "{codes:?}");
        let _ = std::fs::remove_dir_all(&root);
    }
}
