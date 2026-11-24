//! Codebases as text trees, for git: one source file per name, a namespaced name under a
//! `(namespace …)` header with short names (`alang export` / `alang import`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use alang_store::{Hash, Kind, MemberRef, Note, NoteSet, Source};
use alang_syntax::{Diagnostic, Form, TopLevel, parse_batch, qualify};

/// The marker file that identifies an export directory, and its contents (format version 1).
pub const MARKER: &str = ".alang-export";
pub const MARKER_TEXT: &str = "alang-export 1\n";

pub fn kind_dir(kind: Kind) -> &'static str {
    match kind {
        Kind::Data => "types",
        Kind::Term => "terms",
        Kind::Spec => "specs",
        Kind::Law => "laws",
    }
}

pub fn io(code: &str, what: &str, p: &Path, e: std::io::Error) -> Diagnostic {
    Diagnostic::new(code, format!("cannot {what} `{}`: {e}", p.display()))
}

/// The file extension of an exported source file.
pub const EXT: &str = ".al";
/// The directory, beside the kind directories, that holds note sidecars (for types and terms).
pub const DOCS: &str = "docs";
/// The file extension of a note sidecar.
const DOC_EXT: &str = ".md";
/// The header that starts each note in a sidecar.
const NOTE_HEADER: &str = "## #";
/// The file, beside the kind directories, that holds locks.
const LOCKS: &str = "locks.txt";

pub fn encode_component(s: &str) -> String {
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

pub fn decode_component(s: &str) -> Result<String, String> {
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

/// The path components (relative to a kind directory) for `name`, with extension `ext`.
fn name_to_rel_ext(name: &str, ext: &str) -> Vec<String> {
    let mut parts: Vec<String> = if name.split('.').all(|s| !s.is_empty()) {
        name.split('.').map(encode_component).collect()
    } else {
        vec![encode_component(name)]
    };
    if let Some(last) = parts.last_mut() {
        last.push_str(ext);
    }
    parts
}

/// The name for a relative path, which must be exactly `name_to_rel_ext(name, ext)`.
fn rel_to_name_ext(parts: &[&str], ext: &str) -> Result<String, String> {
    let shown = parts.join("/");
    let Some((last, dirs)) = parts.split_last() else {
        return Err("empty path".into());
    };
    let Some(stem) = last.strip_suffix(ext) else {
        return Err(format!("`{shown}` does not end in `{ext}`"));
    };
    let mut segments = Vec::new();
    for c in dirs.iter().copied().chain([stem]) {
        segments.push(decode_component(c)?);
    }
    let name = segments.join(".");
    if name.is_empty() || name_to_rel_ext(&name, ext) != parts {
        return Err(format!("`{shown}` is not the canonical path of a name"));
    }
    Ok(name)
}

/// The path components (relative to its kind directory: `types/`, `terms/`, `specs/` or `laws/`)
/// for `name`.
pub fn name_to_rel(name: &str) -> Vec<String> {
    name_to_rel_ext(name, EXT)
}

/// The name for a relative path, which must be exactly `name_to_rel` of that name.
pub fn rel_to_name(parts: &[&str]) -> Result<String, String> {
    rel_to_name_ext(parts, EXT)
}

/// A name's notes as a sidecar file. Each note is a `## #ID CREATED @HASH.IDX` header followed by
/// its text, with a blank line between notes. A text line that starts with `## #` or `\` gets a
/// leading `\`.
pub fn render_notes(notes: &[Note]) -> String {
    let mut out = String::new();
    for (i, n) in notes.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(&format!(
            "{NOTE_HEADER}{} {} @{}.{}\n",
            n.id, n.created, n.at.hash, n.at.idx
        ));
        for line in n.text.split('\n') {
            if line.starts_with(NOTE_HEADER) || line.starts_with('\\') {
                out.push('\\');
            }
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn parse_header(line: &str) -> Result<(u32, String, MemberRef), String> {
    let bad = || format!("bad note header `{line}`");
    let rest = line.strip_prefix(NOTE_HEADER).ok_or_else(bad)?;
    let parts: Vec<&str> = rest.split(' ').collect();
    let [id, created, at] = parts.as_slice() else {
        return Err(bad());
    };
    let id: u32 = id.parse().ok().filter(|&i| i > 0).ok_or_else(bad)?;
    let (hex, idx) = at
        .strip_prefix('@')
        .and_then(|a| a.rsplit_once('.'))
        .ok_or_else(bad)?;
    let hash = Hash::from_hex(hex).ok_or_else(bad)?;
    let idx: u32 = idx.parse().map_err(|_| bad())?;
    if created.is_empty() {
        return Err(bad());
    }
    Ok((id, created.to_string(), MemberRef { hash, idx }))
}

/// Sets the last note's text from its body `lines`, unescaped, and clears them. Every note but
/// the last must end with the blank separator line, which is dropped.
fn finish_note(out: &mut [Note], lines: &mut Vec<&str>, last: bool) -> Result<(), String> {
    let Some(n) = out.last_mut() else {
        return Ok(());
    };
    if !last && lines.pop() != Some("") {
        return Err(format!("note #{} is not followed by a blank line", n.id));
    }
    let unescaped: Vec<&str> = lines
        .iter()
        .map(|l| l.strip_prefix('\\').unwrap_or(l))
        .collect();
    n.text = unescaped.join("\n");
    if n.text.trim().is_empty() {
        return Err(format!("note #{} has no text", n.id));
    }
    lines.clear();
    Ok(())
}

/// The notes in a sidecar written by `render_notes`. Staleness is left `false`; the store works
/// it out.
pub fn parse_notes(text: &str) -> Result<Vec<Note>, String> {
    let body = text
        .strip_suffix('\n')
        .ok_or("the file is empty or does not end in a newline")?;
    let mut out: Vec<Note> = Vec::new();
    let mut lines: Vec<&str> = Vec::new();
    for line in body.split('\n') {
        if line.starts_with(NOTE_HEADER) {
            finish_note(&mut out, &mut lines, false)?;
            let (id, created, at) = parse_header(line)?;
            if out.iter().any(|n| n.id == id) {
                return Err(format!("note #{id} appears twice"));
            }
            out.push(Note {
                id,
                text: String::new(),
                created,
                at,
                stale: false,
            });
        } else if out.is_empty() {
            return Err("text before the first note header".into());
        } else {
            lines.push(line);
        }
    }
    finish_note(&mut out, &mut lines, true)?;
    Ok(out)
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
pub fn check_target(dir: &Path) -> Result<(), Diagnostic> {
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
            && n.as_str() != DOCS
            && n.as_str() != LOCKS
            && n.as_str() != ".DS_Store"
            && !Kind::ALL.iter().any(|k| kind_dir(*k) == n.as_str())
    }) {
        return Err(not_export(&format!("also holds `{n}`")));
    }
    Ok(())
}

pub fn write_into(
    sources: &[Source],
    notes: &[NoteSet],
    locks: &[LockLine],
    tmp: &Path,
) -> Result<(), Diagnostic> {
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
    for set in notes {
        let mut p = tmp.join(DOCS).join(kind_dir(set.kind));
        p.extend(name_to_rel_ext(&set.name, DOC_EXT));
        write(&p, &render_notes(&set.notes))?;
    }
    if !locks.is_empty() {
        write(&tmp.join(LOCKS), &render_locks(locks))?;
    }
    Ok(())
}

/// Writes `sources` and their notes as a tree under `dir`, replacing a previous export there.
pub fn write_tree(
    sources: &[Source],
    notes: &[NoteSet],
    locks: &[LockLine],
    dir: &Path,
) -> Result<(), Vec<Diagnostic>> {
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
    let result = write_into(sources, notes, locks, &tmp).and_then(|()| {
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
pub fn walk(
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

/// Checks one file's text: exactly one form, of `kind`, that defines `name` (for a spec, whose
/// target is `name`) once its `namespace` directive is applied.
pub fn check_file(kind: Kind, name: &str, shown: &str, text: &str) -> Result<(), Vec<Diagnostic>> {
    let batch = parse_batch(text).map_err(|ds| {
        ds.into_iter()
            .map(|mut d| {
                d.message = format!("in `{shown}`: {}", d.message);
                d
            })
            .collect::<Vec<_>>()
    })?;
    let ns = batch.directives.namespace.as_deref().unwrap_or("");
    let ok = match batch.forms.as_slice() {
        [f] => {
            let k = match f {
                Form::Top(TopLevel::Data(_)) => Kind::Data,
                Form::Top(TopLevel::Def(_)) => Kind::Term,
                Form::Spec(_) => Kind::Spec,
                Form::Law(_) | Form::Refines(_) => Kind::Law,
            };
            k == kind && qualify(ns, f.name()) == name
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
        Kind::Law => "law` or `refines",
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

/// One exported lock: `kind name at_hash at_idx locked_at "source"`, the approved source as a
/// JSON string so that it may span lines and hold any character.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockLine {
    pub kind: Kind,
    pub name: String,
    pub at: MemberRef,
    pub locked_at: String,
    pub source: String,
}

pub fn render_locks(locks: &[LockLine]) -> String {
    locks
        .iter()
        .map(|l| {
            format!(
                "{} {} {} {} {} {}\n",
                l.kind.as_str(),
                l.name,
                l.at.hash,
                l.at.idx,
                l.locked_at,
                serde_json::Value::String(l.source.clone())
            )
        })
        .collect()
}

/// Whether `t` starts like `YYYY-MM-DDTHH:MM:SS` and ends with `Z`, a fraction or an offset.
fn looks_like_time(t: &str) -> bool {
    let b = t.as_bytes();
    b.len() >= 20
        && b[..19].iter().enumerate().all(|(i, c)| match i {
            4 | 7 => *c == b'-',
            10 => *c == b'T',
            13 | 16 => *c == b':',
            _ => c.is_ascii_digit(),
        })
        && matches!(b[19], b'Z' | b'.' | b'+' | b'-')
}

pub fn parse_locks(text: &str) -> Result<Vec<LockLine>, String> {
    let mut out = Vec::new();
    for (i, line) in text
        .lines()
        .enumerate()
        .filter(|(_, l)| !l.trim().is_empty())
    {
        let bad = || {
            format!(
                "line {}: expected `KIND NAME HASH IDX TIME \"SOURCE\"`, got `{line}`",
                i + 1
            )
        };
        let parts: Vec<&str> = line.splitn(6, ' ').collect();
        let [k, name, h, idx, at, src] = parts.as_slice() else {
            return Err(bad());
        };
        let kind = Kind::ALL
            .into_iter()
            .find(|x| x.as_str() == *k && x.is_prop())
            .ok_or_else(bad)?;
        let hash = Hash::from_hex(h).ok_or_else(bad)?;
        let idx: u32 = idx.parse().map_err(|_| bad())?;
        let source: String = serde_json::from_str(src).map_err(|_| bad())?;
        if !looks_like_time(at) {
            return Err(format!(
                "line {}: `{at}` is not an RFC 3339 time like 2026-11-24T10:15:00Z",
                i + 1
            ));
        }
        if out
            .iter()
            .any(|l: &LockLine| l.kind == kind && l.name == *name)
        {
            return Err(format!(
                "line {}: the {} `{name}` is locked twice",
                i + 1,
                kind.as_str()
            ));
        }
        out.push(LockLine {
            kind,
            name: name.to_string(),
            at: MemberRef { hash, idx },
            locked_at: at.to_string(),
            source,
        });
    }
    Ok(out)
}

/// The locks in `dir/locks.txt`, or none if there is no such file.
pub fn read_locks(dir: &Path) -> Result<Vec<LockLine>, Vec<Diagnostic>> {
    let p = dir.join(LOCKS);
    if !p.exists() {
        return Ok(Vec::new());
    }
    let text = std::fs::read_to_string(&p).map_err(|e| vec![io("import.io", "read", &p, e)])?;
    parse_locks(&text.replace("\r\n", "\n")).map_err(|why| {
        vec![Diagnostic::new(
            "import.bad_locks",
            format!("`{LOCKS}`: {why}"),
        )]
    })
}

/// Reads the note sidecars under `dir/docs`. Each must belong to a name in `sources`
/// (`import.orphan_note`) and parse (`import.bad_note`). Sorted like `sources`.
pub fn read_notes(dir: &Path, sources: &[Source]) -> Result<Vec<NoteSet>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for kind in [Kind::Data, Kind::Term] {
        let root = dir.join(DOCS).join(kind_dir(kind));
        if !root.exists() {
            continue;
        }
        let mut files = Vec::new();
        walk(&root, &mut Vec::new(), &mut files, &mut errs);
        for (parts, path) in files {
            let shown = format!("{DOCS}/{}/{}", kind_dir(kind), parts.join("/"));
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            let name = match rel_to_name_ext(&refs, DOC_EXT) {
                Ok(n) => n,
                Err(why) => {
                    errs.push(Diagnostic::new(
                        "import.bad_path",
                        format!("`{shown}`: {why}"),
                    ));
                    continue;
                }
            };
            if !sources.iter().any(|s| s.kind == kind && s.name == name) {
                errs.push(
                    Diagnostic::new(
                        "import.orphan_note",
                        format!(
                            "`{shown}` holds notes for `{name}`, which the tree does not define"
                        ),
                    )
                    .hint("remove the file, or restore the name's source file"),
                );
                continue;
            }
            let text = match std::fs::read_to_string(&path) {
                Ok(t) => t,
                Err(e) => {
                    errs.push(io("import.io", "read", &path, e));
                    continue;
                }
            };
            match parse_notes(&text.replace("\r\n", "\n")) {
                Ok(notes) => out.push(NoteSet { kind, name, notes }),
                Err(why) => errs.push(Diagnostic::new(
                    "import.bad_note",
                    format!("`{shown}`: {why}"),
                )),
            }
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    out.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    Ok(out)
}

/// Creates a codebase at `path` holding `sources`, each file one batch with its own directives,
/// all defined together, with `notes` restored onto their names. An error pathed `source[i]`
/// gets the path of file `i`. The work runs on a thread with the worker's large stack, and the
/// codebase is closed before this returns.
pub fn define_into(
    path: &Path,
    sources: Vec<Source>,
    notes: Vec<NoteSet>,
    locks: Vec<LockLine>,
) -> Result<Vec<alang_store::Item>, Vec<Diagnostic>> {
    let path = path.to_path_buf();
    let shown: Vec<String> = sources
        .iter()
        .map(|s| format!("{}/{}", kind_dir(s.kind), name_to_rel(&s.name).join("/")))
        .collect();
    let texts: Vec<String> = sources.into_iter().map(|s| s.source).collect();
    std::thread::Builder::new()
        .name("alang-import".into())
        .stack_size(crate::worker::STACK)
        .spawn(move || {
            let mut cb = alang_store::Codebase::open(&path).map_err(|d| vec![d])?;
            let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
            let items = cb.define_batches(&refs).map_err(|mut ds| {
                for d in &mut ds {
                    let i = d.path.as_deref().and_then(|p| {
                        p.strip_prefix("source[")?
                            .strip_suffix(']')?
                            .parse::<usize>()
                            .ok()
                    });
                    if let Some(f) = i.and_then(|i| shown.get(i)) {
                        d.path = Some(f.clone());
                    }
                }
                ds
            })?;
            for set in &notes {
                cb.restore_notes(set).map_err(|d| vec![d])?;
            }
            for l in &locks {
                cb.restore_lock(l.kind, &l.name, l.at, &l.locked_at, &l.source)
                    .map_err(|d| vec![d])?;
            }
            Ok(items.items)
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
    fn a_refines_file_is_a_law() {
        assert!(check_file(Kind::Law, "agree", "laws/agree.al", "(refines agree f g)").is_ok());
        let e = check_file(Kind::Law, "other", "laws/other.al", "(refines agree f g)").unwrap_err();
        assert_eq!(e[0].code, "import.name_mismatch");
        assert!(e[0].message.contains("`refines`"), "{}", e[0].message);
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
        write_tree(&first, &[], &[], &dir).unwrap();
        let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap();
        assert_eq!(read(MARKER), MARKER_TEXT);
        assert_eq!(read("types/Box.al"), "(data (Box a) (MkBox a))\n");
        assert_eq!(read("terms/list/length.al"), "(def list.length 0)\n");
        // A second export replaces the tree: `old` disappears.
        write_tree(&first[..2], &[], &[], &dir).unwrap();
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
            write_tree(&one, &[], &[], &dir).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // An export directory that also holds something else.
        let dir = root.join("mixed");
        write_tree(&one, &[], &[], &dir).unwrap();
        std::fs::create_dir_all(dir.join(".git")).unwrap();
        assert_eq!(
            write_tree(&one, &[], &[], &dir).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // Names that differ only by case.
        let two = vec![
            src(Kind::Term, "fooBar", "(def fooBar 1)"),
            src(Kind::Term, "foobar", "(def foobar 2)"),
        ];
        let d = write_tree(&two, &[], &[], &root.join("case")).unwrap_err();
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
        write_tree(&sources, &[], &[], &dir).unwrap();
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
        write_tree(&[src(Kind::Term, "f", "(def f 1)")], &[], &[], &dir).unwrap();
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

    // `Hash`, `MemberRef`, `Note` and `NoteSet` come in through `use super::*`.
    fn note(id: u32, text: &str) -> Note {
        Note {
            id,
            text: text.into(),
            created: "2026-11-24T10:15:00Z".into(),
            at: MemberRef {
                hash: Hash([0xab; 32]),
                idx: 1,
            },
            stale: false,
        }
    }

    #[test]
    fn notes_render_and_parse_back() {
        let notes = vec![
            note(2, "plain"),
            note(
                5,
                "line one\n\n## #9 looks like a header\n\\starts with a backslash\n  indented",
            ),
            note(7, "\nstarts blank"),
        ];
        let text = render_notes(&notes);
        assert!(
            text.starts_with(&format!(
                "## #2 2026-11-24T10:15:00Z @{}.1\nplain\n\n## #5 ",
                "ab".repeat(32)
            )),
            "{text}"
        );
        assert!(text.contains("\n\\## #9 looks"), "{text}");
        assert!(text.contains("\n\\\\starts"), "{text}");
        assert!(text.ends_with("starts blank\n"), "{text}");
        assert_eq!(parse_notes(&text), Ok(notes));
    }

    #[test]
    fn bad_sidecars_are_rejected() {
        let at = format!("@{}.0", "ab".repeat(32));
        for bad in [
            "".to_string(),
            "text before any header\n".to_string(),
            format!("## #x 2026-11-24T10:15:00Z {at}\nt\n"),
            format!("## #0 2026-11-24T10:15:00Z {at}\nt\n"),
            "## #1 2026-11-24T10:15:00Z @nothex.0\nt\n".to_string(),
            format!("## #1 2026-11-24T10:15:00Z {at} extra\nt\n"),
            format!("## #1 d {at}\na\n\n## #1 d {at}\nb\n"),
            format!("## #1 d {at}\na\nno separator\n## #2 d {at}\nb\n"),
            format!("## #1 d {at}\n \n"),
        ] {
            assert!(parse_notes(&bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn note_sidecars_round_trip_through_the_tree() {
        let root = temp("notes");
        let dir = root.join("src");
        let sources = vec![
            src(Kind::Data, "Box", "(data (Box a) (MkBox a))"),
            src(Kind::Term, "<=", "(def <= 1)"),
            src(Kind::Term, "f", "(def f 1)"),
        ];
        let notes = vec![
            NoteSet {
                kind: Kind::Data,
                name: "Box".into(),
                notes: vec![note(1, "boxed")],
            },
            NoteSet {
                kind: Kind::Term,
                name: "<=".into(),
                notes: vec![note(3, "less or equal")],
            },
        ];
        write_tree(&sources, &notes, &[], &dir).unwrap();
        assert!(dir.join("docs/types/Box.md").is_file());
        assert!(dir.join("docs/terms/%3C%3D.md").is_file());
        assert!(!dir.join("docs/terms/f.md").exists(), "no notes, no file");
        // A re-export over a tree that has docs/ is allowed.
        write_tree(&sources, &notes, &[], &dir).unwrap();
        let back = read_tree(&dir).unwrap();
        assert_eq!(read_notes(&dir, &back), Ok(notes));
        // A sidecar for a name with no source is an orphan.
        std::fs::write(
            dir.join("docs/terms/gone.md"),
            render_notes(&[note(1, "x")]),
        )
        .unwrap();
        let ds = read_notes(&dir, &back).unwrap_err();
        assert_eq!(ds[0].code, "import.orphan_note");
        // A malformed one is reported with its path.
        std::fs::remove_file(dir.join("docs/terms/gone.md")).unwrap();
        std::fs::write(dir.join("docs/terms/f.md"), "junk\n").unwrap();
        let ds = read_notes(&dir, &back).unwrap_err();
        assert_eq!(ds[0].code, "import.bad_note");
        assert!(
            ds[0].message.contains("docs/terms/f.md"),
            "{}",
            ds[0].message
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn locks_render_and_parse_back_with_any_source() {
        let l = |name: &str, source: &str| LockLine {
            kind: Kind::Law,
            name: name.into(),
            at: MemberRef {
                hash: Hash([0xab; 32]),
                idx: 2,
            },
            locked_at: "2026-11-24T10:15:00Z".into(),
            source: source.into(),
        };
        let locks = vec![
            l("a", "(law a (fn (x) x))"),
            l("b", "multi\nline \"quoted\" \\ é \r\n\t end\n\n"),
        ];
        let text = render_locks(&locks);
        assert_eq!(text.lines().count(), 2, "{text}");
        assert!(text.starts_with("law a "), "{text}");
        assert_eq!(parse_locks(&text), Ok(locks));
        for bad in [
            "law a nothex 1 t \"s\"\n",
            "term a 00 1 t \"s\"\n",
            "law a\n",
        ] {
            assert!(parse_locks(bad).is_err(), "{bad:?}");
        }
        let h = "ab".repeat(32);
        assert!(parse_locks(&format!("law a {h} 1 t unquoted\n")).is_err());
        // A bad time, and a name locked twice.
        assert!(parse_locks(&format!("law a {h} 1 yesterday \"s\"\n")).is_err());
        let line = format!("law a {h} 1 2026-11-24T10:15:00Z \"s\"\n");
        assert!(parse_locks(&line).is_ok());
        let err = parse_locks(&format!("{line}{line}")).unwrap_err();
        assert!(err.contains("`a` is locked twice"), "{err}");
        // The same name as a spec row and as a law is fine.
        let both = format!("{line}spec a {h} 1 2026-11-24T10:15:00Z \"s\"\n");
        assert_eq!(parse_locks(&both).unwrap().len(), 2);
    }

    #[test]
    fn crlf_sidecars_import() {
        let root = temp("crlf");
        let dir = root.join("src");
        let sources = vec![src(Kind::Term, "f", "(def f 1)")];
        let notes = vec![NoteSet {
            kind: Kind::Term,
            name: "f".into(),
            notes: vec![note(1, "one\ntwo"), note(2, "three")],
        }];
        write_tree(&sources, &[], &[], &dir).unwrap();
        let lf = render_notes(&notes[0].notes);
        std::fs::create_dir_all(dir.join("docs/terms")).unwrap();
        std::fs::write(dir.join("docs/terms/f.md"), lf.replace('\n', "\r\n")).unwrap();
        assert_eq!(read_notes(&dir, &sources), Ok(notes));
        let _ = std::fs::remove_dir_all(&root);
    }
}
