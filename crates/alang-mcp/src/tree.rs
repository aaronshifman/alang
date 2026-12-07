//! Codebases as text trees, for git: one source file per name, a namespaced name under a
//! `(namespace …)` header with short names (`alang export` / `alang import`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use alang_store::{Bundle, Hash, Kind, Manifest, MemberRef, Note, NoteSet, Source};
use alang_syntax::{ConformsDecl, Diagnostic, Form, TopLevel, parse_batch, prop_name, qualify};

/// The marker file that identifies an export directory, and its contents (format version 2).
/// The eval sandbox protects every directory holding it, so the name is defined there.
pub const MARKER: &str = alang_interp::sandbox::EXPORT_MARKER;
pub const MARKER_TEXT: &str = "alang-export 2\n";
/// Trees written before S1 (argument order, image format 5): their sources call builtins and std
/// in the old order, so they are refused until a person has rewritten them.
const MARKER_BEFORE_S1: &str = "alang-export 1\n";

pub fn kind_dir(kind: Kind) -> &'static str {
    match kind {
        Kind::Data => "types",
        Kind::Term => "terms",
        Kind::Spec => "specs",
        Kind::Law => "laws",
        Kind::Assumption => "assumptions",
        Kind::Effect => "effects",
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
/// The manifest file of a bundle (namespaces spec §5.1).
pub const MANIFEST: &str = "lib.toml";
/// The directory of a bundle that holds its nested dependency bundles, one per key.
pub const DEPS: &str = "lib";
/// The directory of an export that holds its mounted libraries, one directory per mount
/// segment (plan D16).
pub const MOUNTS: &str = "libs";

/// Where a new image mounts std.
const STD_MOUNT: &str = "lib.std";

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

/// The name for a note sidecar's path relative to `docs/<kind dir>/`, which must be exactly the
/// path `write_into` gives that name's sidecar.
pub fn doc_rel_to_name(parts: &[&str]) -> Result<String, String> {
    rel_to_name_ext(parts, DOC_EXT)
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
            && n.as_str() != MANIFEST
            && n.as_str() != DEPS
            && n.as_str() != MOUNTS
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
/// `extra` writes anything else (a manifest, bundles) into the temporary directory before it
/// replaces `dir`.
pub fn write_tree(
    sources: &[Source],
    notes: &[NoteSet],
    locks: &[LockLine],
    dir: &Path,
    extra: &dyn Fn(&Path) -> Result<(), Diagnostic>,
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
    let result = write_into(sources, notes, locks, &tmp)
        .and_then(|()| extra(&tmp))
        .and_then(|()| {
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

/// Writes `b`'s manifest and its dependencies (each under `lib/<key>/`) into `dir`, which already
/// holds `b`'s tree.
fn write_bundle_rest(b: &Bundle, dir: &Path) -> Result<(), Diagnostic> {
    let m = dir.join(MANIFEST);
    std::fs::write(&m, b.manifest.render()).map_err(|e| io("export.io", "write", &m, e))?;
    for (key, dep) in &b.deps {
        let d = dir.join(DEPS).join(encode_component(key));
        std::fs::create_dir_all(&d).map_err(|e| io("export.io", "create", &d, e))?;
        write_bundle_into(dep, &d)?;
    }
    Ok(())
}

/// Writes `b` into the directory `dir` (missing or empty): its tree, its manifest, and each
/// dependency under `lib/<key>/` (plan D13).
pub fn write_bundle_into(b: &Bundle, dir: &Path) -> Result<(), Diagnostic> {
    write_into(&b.sources, &b.notes, &[], dir)?;
    write_bundle_rest(b, dir)
}

/// Writes `b` to `dir` (missing, empty, or a previous bundle or export), replacing it whole.
pub fn write_bundle(b: &Bundle, dir: &Path) -> Result<(), Vec<Diagnostic>> {
    write_tree(&b.sources, &b.notes, &[], dir, &|tmp| {
        write_bundle_rest(b, tmp)
    })
}

/// Writes `b`, mounted at `mount`, into the export being built in `tmp`: at
/// `libs/<seg>/<seg>/…/`, one directory per mount segment (plan D16).
pub fn write_mount(b: &Bundle, tmp: &Path, mount: &str) -> Result<(), Diagnostic> {
    let mut d = tmp.join(MOUNTS);
    d.extend(mount.split('.').map(encode_component));
    std::fs::create_dir_all(&d).map_err(|e| io("export.io", "create", &d, e))?;
    write_bundle_into(b, &d)
}

/// Rejects top-level mounts whose `libs/` directories would collide on a case-insensitive
/// filesystem: equal ignoring ASCII case, or one inside the other ignoring case.
pub fn check_mount_collisions(mounts: &[String]) -> Result<(), Vec<Diagnostic>> {
    let path = |m: &str| {
        m.split('.')
            .map(encode_component)
            .collect::<Vec<_>>()
            .join("/")
            .to_ascii_lowercase()
    };
    let paths: Vec<String> = mounts.iter().map(|m| path(m)).collect();
    let mut errs = Vec::new();
    for (i, a) in paths.iter().enumerate() {
        for (j, b) in paths.iter().enumerate().skip(i + 1) {
            let inside = |x: &str, y: &str| y.starts_with(x) && y[x.len()..].starts_with('/');
            if a == b || inside(a, b) || inside(b, a) {
                errs.push(
                    Diagnostic::new(
                        "export.path_collision",
                        format!(
                            "the libraries at `{}` and `{}` would share a directory under \
                             `{MOUNTS}/` on a case-insensitive filesystem",
                            mounts[i], mounts[j]
                        ),
                    )
                    .hint("remove one of them, or install it at another mount"),
                );
            }
        }
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// The one name segment the directory name `name` spells: it must decode, hold no `.`, and be
/// written exactly as `encode_component` writes it, so that no directory aliases another.
fn dir_segment(name: &str) -> Result<String, String> {
    let seg = decode_component(name)?;
    if seg.is_empty() || seg.contains('.') {
        return Err(format!("`{name}` is not one name segment"));
    }
    if encode_component(&seg) != name {
        return Err(format!(
            "`{name}` is not the canonical spelling of `{seg}` (`{}`)",
            encode_component(&seg)
        ));
    }
    Ok(seg)
}

fn bad_bundle(why: String) -> Diagnostic {
    Diagnostic::new("lib.bad_bundle", why)
        .hint("a bundle is a directory written by `alang lib pack`")
}

/// The visible subdirectories of `dir`, sorted by name.
fn subdirs(dir: &Path) -> Result<Vec<(String, PathBuf)>, Diagnostic> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(dir).map_err(|e| io("import.io", "read", dir, e))? {
        let e = e.map_err(|e| io("import.io", "read", dir, e))?;
        let name = e.file_name().to_string_lossy().into_owned();
        if !name.starts_with('.') && e.path().is_dir() {
            out.push((name, e.path()));
        }
    }
    out.sort();
    Ok(out)
}

/// Reads the bundle at `dir` (namespaces spec §5.1). A missing or malformed `lib.toml`, a missing
/// `.alang-export` marker, or a dependency directory whose name does not decode is
/// `lib.bad_bundle`. Notes come back not stale.
pub fn read_bundle(dir: &Path) -> Result<Bundle, Vec<Diagnostic>> {
    let m = dir.join(MANIFEST);
    let text = std::fs::read_to_string(&m)
        .map_err(|e| vec![bad_bundle(format!("cannot read `{}`: {e}", m.display()))])?;
    let manifest = Manifest::parse(&text.replace("\r\n", "\n")).map_err(|d| vec![d])?;
    let sources = read_tree(dir).map_err(|ds| {
        ds.into_iter()
            .map(|d| {
                if d.code == "import.not_export_dir" {
                    bad_bundle(d.message)
                } else {
                    d
                }
            })
            .collect::<Vec<_>>()
    })?;
    // `write_into` ends each file with a newline; take it off again, so a bundle read back
    // equals the one packed.
    let sources: Vec<Source> = sources
        .into_iter()
        .map(|mut s| {
            if let Some(t) = s.source.strip_suffix('\n') {
                s.source = t.strip_suffix('\r').unwrap_or(t).to_string();
            }
            s
        })
        .collect();
    let notes = read_notes(dir, &sources)?;
    let mut deps = Vec::new();
    let deps_dir = dir.join(DEPS);
    if deps_dir.is_dir() {
        for (name, path) in subdirs(&deps_dir).map_err(|d| vec![d])? {
            let key = dir_segment(&name)
                .map_err(|why| vec![bad_bundle(format!("`{}`: {why}", path.display()))])?;
            deps.push((key, read_bundle(&path)?));
        }
    }
    Ok(Bundle {
        manifest,
        sources,
        notes,
        deps,
    })
}

/// The bundles under an export's `libs/`, each with the mount its path spells (plan D16). A
/// directory holding `lib.toml` is a bundle; any other is one more mount segment.
pub fn read_mounts(dir: &Path) -> Result<Vec<(String, Bundle)>, Vec<Diagnostic>> {
    fn go(
        d: &Path,
        segs: &mut Vec<String>,
        out: &mut Vec<(String, Bundle)>,
    ) -> Result<(), Vec<Diagnostic>> {
        if d.join(MANIFEST).is_file() {
            if segs.is_empty() {
                return Err(vec![
                    Diagnostic::new(
                        "import.bad_path",
                        format!(
                            "`{}` is a bundle directly in `{MOUNTS}/`, which names no mount",
                            d.display()
                        ),
                    )
                    .hint(format!(
                        "put it at `{MOUNTS}/<seg>/…/`, one directory per mount segment"
                    )),
                ]);
            }
            out.push((segs.join("."), read_bundle(d)?));
            return Ok(());
        }
        for (name, path) in subdirs(d).map_err(|d| vec![d])? {
            let seg = dir_segment(&name).map_err(|why| {
                vec![Diagnostic::new(
                    "import.bad_path",
                    format!("`{}`: {why}", path.display()),
                )]
            })?;
            segs.push(seg);
            go(&path, segs, out)?;
            segs.pop();
        }
        Ok(())
    }
    let root = dir.join(MOUNTS);
    let mut out = Vec::new();
    if root.is_dir() {
        go(&root, &mut Vec::new(), &mut out)?;
    }
    Ok(out)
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
    // A two-argument `(conforms H E)` names no row: the file needs the law it holds.
    let lawless = matches!(
        batch.forms.as_slice(),
        [Form::Conforms(ConformsDecl { law: None, .. })]
    );
    let ok = match batch.forms.as_slice() {
        [f] => {
            let k = match f {
                Form::Top(TopLevel::Effect(_)) => Kind::Effect,
                Form::Top(TopLevel::Data(_)) => Kind::Data,
                Form::Top(TopLevel::Def(_)) => Kind::Term,
                Form::Spec(_) => Kind::Spec,
                Form::Law(_) | Form::Refines(_) | Form::EffectLaw(_) | Form::Conforms(_) => {
                    Kind::Law
                }
                Form::AssumeTotal(_) => Kind::Assumption,
            };
            // An effect law's and a conformance's rows are named `E/L` and `H/L`, not after
            // the effect or handler their form names. A file holds one row, so a `conforms`
            // without its law (one row per law of the effect) names none.
            let bound = match f {
                Form::EffectLaw(l) => Some(prop_name(&l.effect, &l.law.name)),
                Form::Conforms(ConformsDecl { handler, law, .. }) => {
                    law.as_ref().map(|law| prop_name(handler, law))
                }
                _ => Some(f.name().to_string()),
            };
            k == kind && bound.is_some_and(|b| qualify(ns, &b) == name)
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
        Kind::Law => "law`, `refines`, `effect-law` or `conforms",
        Kind::Assumption => "assume-total",
        Kind::Effect => "effect",
    };
    let d = Diagnostic::new(
        "import.name_mismatch",
        format!("`{shown}` must hold exactly one `{form}` form named `{name}`"),
    );
    Err(vec![if lawless {
        d.hint("a conformance file names one law: (conforms H E L)")
    } else {
        d
    }])
}

/// Reads and checks an export tree, returning its sources sorted by (kind, name).
pub fn read_tree(dir: &Path) -> Result<Vec<Source>, Vec<Diagnostic>> {
    let marker = dir.join(MARKER);
    match std::fs::read_to_string(&marker) {
        Ok(t) if t == MARKER_TEXT => {}
        Ok(t) if t == MARKER_BEFORE_S1 => {
            // An old std bundle is dropped, not edited.
            let hint = if dir.ends_with(Path::new(MOUNTS).join(DEPS).join("std")) {
                "delete this directory instead of editing it (the new image gets the current std) \
                 and import again"
            } else {
                "edit its sources to the new order (an operation takes the value it works on \
                 last: (take n xs), (map-put k v m), (send v ch), (write-file text path)), then \
                 change the first line of its .alang-export to `alang-export 2` and import \
                 again; delete the export's libs/lib/std instead of editing it (the new image \
                 gets the current std), edit and re-mark any other bundle under libs the same \
                 way, and when the import refuses one with lib.state_mismatch, set `state` in \
                 its lib.toml (and in its parent's [deps.NAME] entry, if nested) to the hash the \
                 error reports"
            };
            return Err(vec![
                Diagnostic::new(
                    "import.needs_rewrite",
                    format!(
                        "`{}` was exported by an alang from before S1, which changed argument \
                         order: its sources call builtins and std in the old order",
                        dir.display()
                    ),
                )
                .hint(hint),
            ]);
        }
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
            .find(|x| x.as_str() == *k && x.is_lockable())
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
    for kind in [Kind::Data, Kind::Term, Kind::Effect] {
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

/// What `alang export` writes of a codebase.
pub struct Snapshot {
    pub sources: Vec<Source>,
    pub notes: Vec<NoteSet>,
    pub locks: Vec<alang_store::Lock>,
    /// Every mounted library, nested ones included.
    pub libs: Vec<alang_store::Lib>,
    /// Each top-level mount, packed as it stands (plan D16); nested ones travel inside it.
    pub bundles: Vec<(String, Bundle)>,
}

impl Snapshot {
    /// Gathers what `export` writes of `cb`. Fails with `export.todo_pending` while `todo` has
    /// entries. Reads only, so it also works on an image opened with `open_legacy`.
    pub fn of(cb: &alang_store::Codebase) -> Result<Snapshot, Vec<Diagnostic>> {
        let one = |d| vec![d];
        let sources = cb.sources().map_err(one)?;
        let notes = cb.all_notes().map_err(one)?;
        let locks = cb.locks().map_err(one)?;
        let libs = cb.libs().map_err(one)?;
        let mut bundles = Vec::new();
        for l in &libs {
            let nested = libs
                .iter()
                .any(|o| l.mount.starts_with(&format!("{}.", o.mount)));
            if !nested {
                bundles.push((
                    l.mount.clone(),
                    cb.pack(&l.mount, Some(&l.name), Some(&l.version))?,
                ));
            }
        }
        Ok(Snapshot {
            sources,
            notes,
            locks,
            libs,
            bundles,
        })
    }

    pub fn lock_lines(&self) -> Vec<LockLine> {
        self.locks
            .iter()
            .map(|l| LockLine {
                kind: l.kind,
                name: l.name.clone(),
                at: l.at,
                locked_at: l.locked_at.clone(),
                source: l.source.clone(),
            })
            .collect()
    }

    /// Writes the snapshot as an export tree at `dir` (see `write_tree`).
    pub fn write(&self, dir: &Path) -> Result<(), Vec<Diagnostic>> {
        let mounts: Vec<String> = self.bundles.iter().map(|(m, _)| m.clone()).collect();
        check_mount_collisions(&mounts)?;
        write_tree(
            &self.sources,
            &self.notes,
            &self.lock_lines(),
            dir,
            &|tmp| {
                for (mount, b) in &self.bundles {
                    write_mount(b, tmp, mount)?;
                }
                Ok(())
            },
        )
    }
}

/// How `define_into` treats what it imports.
#[derive(Debug, Clone, Default)]
pub struct ImportOptions {
    /// Set by `alang migrate` (plan A15); `None` for `alang import`.
    pub migration: Option<Migration>,
}

/// What `alang migrate` knows about the old image that its export does not say.
#[derive(Debug, Clone, Default)]
pub struct Migration {
    /// Each top-level mount's recorded `libs.source`.
    pub lib_sources: std::collections::BTreeMap<String, String>,
    /// Lock rows that were `locked` (not drifted): re-locked at their new members.
    pub fresh_locks: Vec<(Kind, String)>,
    /// Notes that were fresh, a mounted library's included: (kind, full name, id), re-pointed
    /// at their names' new members.
    pub fresh_notes: Vec<(Kind, String, u32)>,
}

/// Creates a codebase at `path` holding `sources`, each file one batch with its own directives,
/// all defined together by `import_batches` (which splits off the effects only when two of them
/// share a hash and a user mentions both), with `notes` restored onto their names. First it
/// installs each of `mounts` (read by `read_mounts` from the export at `dir`) at its mount, by
/// mount, recording the bundle's directory (made absolute) as its source (plan D16); when
/// `mounts` has none at `lib.std`, the builtin std is installed there, as for a new image. An
/// error pathed `source[i]` gets the path of file `i`. The work runs on a thread with the
/// worker's large stack, and the codebase is closed before this returns.
///
/// The import is lenient (plan A12): a property the effect rule refuses is stored, in `todo`.
/// Under `opts.migration`, each mount is installed with its recorded source and its state
/// recomputed rather than verified, and fresh notes and locks are re-pointed at the new
/// members (plan A15).
pub fn define_into(
    path: &Path,
    dir: &Path,
    mounts: Vec<(String, Bundle)>,
    sources: Vec<Source>,
    notes: Vec<NoteSet>,
    locks: Vec<LockLine>,
    opts: ImportOptions,
) -> Result<Vec<alang_store::Item>, Vec<Diagnostic>> {
    let path = path.to_path_buf();
    let shown: Vec<String> = sources
        .iter()
        .map(|s| format!("{}/{}", kind_dir(s.kind), name_to_rel(&s.name).join("/")))
        .collect();
    let texts: Vec<String> = sources.into_iter().map(|s| s.source).collect();
    let root = std::path::absolute(dir).unwrap_or_else(|_| dir.to_path_buf());
    let mut mounts: Vec<(String, Bundle, String)> = mounts
        .into_iter()
        .map(|(m, b)| {
            let mut d = root.join(MOUNTS);
            d.extend(m.split('.').map(encode_component));
            let shown = d.display().to_string();
            (m, b, shown)
        })
        .collect();
    // A tree that mounts no std gets the builtin one, as a new image does.
    if !mounts.iter().any(|(m, _, _)| m == STD_MOUNT) {
        let b = crate::stdlib::std_bundle();
        mounts.push((STD_MOUNT.into(), b, crate::stdlib::BUILTIN.into()));
    }
    mounts.sort_by(|a, b| a.0.cmp(&b.0));
    std::thread::Builder::new()
        .name("alang-import".into())
        .stack_size(crate::worker::STACK)
        .spawn(move || {
            let mut cb = alang_store::Codebase::open(&path).map_err(|d| vec![d])?;
            cb.set_lenient_import(true);
            let migration = opts.migration.as_ref();
            for (mount, b, source) in &mounts {
                match migration {
                    Some(m) => {
                        let source = m.lib_sources.get(mount).unwrap_or(source);
                        cb.install_trusted(b, Some(mount), source)?
                    }
                    None => cb.install(b, Some(mount), source)?,
                };
            }
            let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
            let items = cb.import_batches(&refs).map_err(|mut ds| {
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
            for (kind, name, id) in migration.iter().flat_map(|m| &m.fresh_notes) {
                cb.repoint_note(*kind, name, *id).map_err(|d| vec![d])?;
            }
            for l in &locks {
                let fresh = migration.is_some_and(|m| {
                    m.fresh_locks
                        .iter()
                        .any(|(k, n)| *k == l.kind && *n == l.name)
                });
                let at = if fresh {
                    cb.current_member(l.kind, &l.name)
                        .map_err(|d| vec![d])?
                        .unwrap_or(l.at)
                } else {
                    l.at
                };
                cb.restore_lock(l.kind, &l.name, at, &l.locked_at, &l.source)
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
    fn a_conforms_file_without_its_law_gets_a_hint() {
        let e = check_file(Kind::Law, "h/l", "laws/h/l.al", "(conforms h E)").unwrap_err();
        assert_eq!(e[0].code, "import.name_mismatch");
        assert_eq!(
            e[0].hint.as_deref(),
            Some("a conformance file names one law: (conforms H E L)")
        );
        assert!(check_file(Kind::Law, "h/l", "laws/h/l.al", "(conforms h E l)").is_ok());
        let e = check_file(Kind::Law, "x", "laws/x.al", "(refines agree f g)").unwrap_err();
        assert_eq!(e[0].hint, None);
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

    fn temp(tag: &str) -> tempfile::TempDir {
        tempfile::Builder::new()
            .prefix(&format!("alang-tree-{tag}-"))
            .tempdir()
            .unwrap()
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
        let tmp = temp("write");
        let root = tmp.path();
        let dir = root.join("src");
        let first = vec![
            src(Kind::Data, "Box", "(data (Box a) (MkBox a))"),
            src(Kind::Term, "list.length", "(def list.length 0)"),
            src(Kind::Term, "old", "(def old 1)"),
        ];
        write_tree(&first, &[], &[], &dir, &|_| Ok(())).unwrap();
        let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap();
        assert_eq!(read(MARKER), MARKER_TEXT);
        assert_eq!(read("types/Box.al"), "(data (Box a) (MkBox a))\n");
        assert_eq!(read("terms/list/length.al"), "(def list.length 0)\n");
        // A second export replaces the tree: `old` disappears.
        write_tree(&first[..2], &[], &[], &dir, &|_| Ok(())).unwrap();
        assert!(!dir.join("terms/old.al").exists());
        assert!(dir.join("terms/list/length.al").exists());
        assert!(
            !root
                .join(format!("src.tmp-{}", std::process::id()))
                .exists()
        );
    }

    #[test]
    fn write_tree_refuses_foreign_dirs_and_collisions() {
        let tmp = temp("refuse");
        let root = tmp.path();
        // A non-empty directory without the marker.
        let dir = root.join("repo");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("README"), "hi").unwrap();
        let one = vec![src(Kind::Term, "f", "(def f 1)")];
        assert_eq!(
            write_tree(&one, &[], &[], &dir, &|_| Ok(())).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // An export directory that also holds something else.
        let dir = root.join("mixed");
        write_tree(&one, &[], &[], &dir, &|_| Ok(())).unwrap();
        std::fs::create_dir_all(dir.join(".git")).unwrap();
        assert_eq!(
            write_tree(&one, &[], &[], &dir, &|_| Ok(())).unwrap_err()[0].code,
            "export.not_export_dir"
        );
        // Names that differ only by case.
        let two = vec![
            src(Kind::Term, "fooBar", "(def fooBar 1)"),
            src(Kind::Term, "foobar", "(def foobar 2)"),
        ];
        let d = write_tree(&two, &[], &[], &root.join("case"), &|_| Ok(())).unwrap_err();
        assert_eq!(d[0].code, "export.path_collision");
        assert!(d[0].message.contains("fooBar") && d[0].message.contains("foobar"));
        assert!(!root.join("case").exists());
    }

    #[test]
    fn read_tree_round_trips_write_tree() {
        let tmp = temp("read");
        let root = tmp.path();
        let dir = root.join("src");
        let sources = vec![
            src(Kind::Data, "Box", "(data (Box a) (MkBox a))"),
            src(Kind::Term, "<=", "(def <= 1)"),
            src(Kind::Term, "list.length", "(def list.length 0)"),
        ];
        write_tree(&sources, &[], &[], &dir, &|_| Ok(())).unwrap();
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
    }

    #[test]
    fn a_tree_exported_before_s1_needs_a_rewrite() {
        let tmp = tempfile::Builder::new()
            .prefix("alang-export-v1-")
            .tempdir()
            .unwrap();
        let d = tmp.path();
        std::fs::create_dir_all(d.join("terms")).unwrap();
        std::fs::write(d.join(MARKER), "alang-export 1\n").unwrap();
        std::fs::write(d.join("terms/f.al"), "(def f (fn (xs) (take xs 1)))\n").unwrap();
        let e = read_tree(d).unwrap_err();
        assert_eq!(e[0].code, "import.needs_rewrite", "{e:?}");
        assert!(e[0].message.contains("argument order"), "{}", e[0].message);
        let h = e[0].hint.as_deref().unwrap();
        assert!(h.contains("alang-export 2"), "{h}");
        assert!(h.contains("(take n xs)"), "{h}");
        assert!(h.contains("libs/lib/std"), "{h}");
        assert!(h.contains("lib.state_mismatch"), "{h}");
        // An old std bundle is to be deleted, not edited; another bundle is edited.
        let std_dir = d.join(MOUNTS).join(DEPS).join("std");
        let other = d.join(MOUNTS).join(DEPS).join("stdx");
        for b in [&std_dir, &other] {
            std::fs::create_dir_all(b).unwrap();
            std::fs::write(b.join(MARKER), "alang-export 1\n").unwrap();
        }
        let e = read_tree(&std_dir).unwrap_err();
        assert_eq!(e[0].code, "import.needs_rewrite", "{e:?}");
        let h = e[0].hint.as_deref().unwrap();
        assert!(h.starts_with("delete this directory"), "{h}");
        let e = read_tree(&other).unwrap_err();
        assert!(
            e[0].hint
                .as_deref()
                .unwrap()
                .starts_with("edit its sources")
        );
        std::fs::remove_dir_all(d.join(MOUNTS)).unwrap();
        // After the edit and the marker change, it reads.
        std::fs::write(d.join(MARKER), "alang-export 2\n").unwrap();
        std::fs::write(d.join("terms/f.al"), "(def f (fn (xs) (take 1 xs)))\n").unwrap();
        assert_eq!(read_tree(d).unwrap().len(), 1);
    }

    #[test]
    fn read_tree_reports_every_bad_file() {
        let tmp = temp("bad");
        let root = tmp.path();
        // No marker.
        assert_eq!(
            read_tree(root).unwrap_err()[0].code,
            "import.not_export_dir"
        );
        let dir = root.join("src");
        write_tree(
            &[src(Kind::Term, "f", "(def f 1)")],
            &[],
            &[],
            &dir,
            &|_| Ok(()),
        )
        .unwrap();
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
        let tmp = temp("notes");
        let root = tmp.path();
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
        write_tree(&sources, &notes, &[], &dir, &|_| Ok(())).unwrap();
        assert!(dir.join("docs/types/Box.md").is_file());
        assert!(dir.join("docs/terms/%3C%3D.md").is_file());
        assert!(!dir.join("docs/terms/f.md").exists(), "no notes, no file");
        // A re-export over a tree that has docs/ is allowed.
        write_tree(&sources, &notes, &[], &dir, &|_| Ok(())).unwrap();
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
        // An assumption's lock (plan A11) reads back as one.
        let a = parse_locks(&format!(
            "assumption a {h} 0 2026-11-24T10:15:00Z \"(assume-total a)\"\n"
        ))
        .unwrap();
        assert_eq!(
            (a[0].kind, a[0].source.as_str()),
            (Kind::Assumption, "(assume-total a)")
        );
    }

    /// `b` with every note's staleness cleared: notes read from disk are never stale.
    fn fresh(mut b: Bundle) -> Bundle {
        b.notes
            .iter_mut()
            .flat_map(|s| &mut s.notes)
            .for_each(|n| n.stale = false);
        b.deps = b.deps.into_iter().map(|(k, d)| (k, fresh(d))).collect();
        b
    }

    #[test]
    fn bundles_round_trip_through_disk() {
        let tmp = temp("bundle");
        let root = tmp.path();
        let mut a = alang_store::Codebase::open_in_memory().unwrap();
        let mut dev = alang_store::Codebase::open_in_memory().unwrap();
        dev.define("(namespace b)\n(def base 41)").unwrap();
        a.install(
            &dev.pack("b", None, Some("1")).unwrap(),
            Some("a.lib.b"),
            "t",
        )
        .unwrap();
        a.define("(namespace a)\n(def top lib.b.base)").unwrap();
        a.note_add("a.top", "the top").unwrap();
        let b = a.pack("a", None, Some("1")).unwrap();
        assert_eq!(b.deps.len(), 1);
        let dir = root.join("out");
        write_bundle(&b, &dir).unwrap();
        assert!(dir.join(MANIFEST).is_file());
        assert!(dir.join("lib/b/lib.toml").is_file());
        assert!(dir.join("lib/b/.alang-export").is_file());
        assert!(dir.join("terms/top.al").is_file());
        assert!(dir.join("docs/terms/top.md").is_file());
        assert_eq!(fresh(read_bundle(&dir).unwrap()), fresh(b.clone()));
        // A second pack over it is allowed.
        write_bundle(&b, &dir).unwrap();
        assert_eq!(fresh(read_bundle(&dir).unwrap()), fresh(b.clone()));
        // A bundle without its manifest, or without its marker, is not a bundle.
        std::fs::remove_file(dir.join(MANIFEST)).unwrap();
        assert_eq!(read_bundle(&dir).unwrap_err()[0].code, "lib.bad_bundle");
        write_bundle(&b, &dir).unwrap();
        std::fs::write(dir.join(MANIFEST), "name = unquoted\n").unwrap();
        assert_eq!(read_bundle(&dir).unwrap_err()[0].code, "lib.bad_bundle");
        write_bundle(&b, &dir).unwrap();
        std::fs::remove_file(dir.join("lib/b").join(MARKER)).unwrap();
        assert_eq!(read_bundle(&dir).unwrap_err()[0].code, "lib.bad_bundle");
        // A dependency directory whose name does not decode.
        write_bundle(&b, &dir).unwrap();
        std::fs::rename(dir.join("lib/b"), dir.join("lib/%FF")).unwrap();
        assert_eq!(read_bundle(&dir).unwrap_err()[0].code, "lib.bad_bundle");
        // Nor may it alias another one: `%62` decodes to `b` but is not how `b` is written, and
        // a key never holds a `.`.
        for alias in ["%62", "a%2Eb"] {
            write_bundle(&b, &dir).unwrap();
            std::fs::rename(dir.join("lib/b"), dir.join("lib").join(alias)).unwrap();
            assert_eq!(
                read_bundle(&dir).unwrap_err()[0].code,
                "lib.bad_bundle",
                "{alias}"
            );
        }
        // A directory that is neither empty nor a bundle is refused.
        let foreign = root.join("foreign");
        std::fs::create_dir_all(&foreign).unwrap();
        std::fs::write(foreign.join("README"), "hi").unwrap();
        assert_eq!(
            write_bundle(&b, &foreign).unwrap_err()[0].code,
            "export.not_export_dir"
        );
    }

    #[test]
    fn mounts_are_written_and_read_by_their_path() {
        let tmp = temp("mounts");
        let root = tmp.path();
        let mut dev = alang_store::Codebase::open_in_memory().unwrap();
        dev.define("(namespace b)\n(def base 41)").unwrap();
        let b = dev.pack("b", None, Some("1")).unwrap();
        let out = root.join("export");
        write_tree(&[], &[], &[], &out, &|tmp| {
            write_mount(&b, tmp, "lib.b")?;
            write_mount(&b, tmp, "vendor.x%y")
        })
        .unwrap();
        assert!(out.join("libs/lib/b/lib.toml").is_file());
        assert!(out.join("libs/vendor/x%25y/lib.toml").is_file());
        let got: Vec<(String, Bundle)> = read_mounts(&out)
            .unwrap()
            .into_iter()
            .map(|(m, b)| (m, fresh(b)))
            .collect();
        assert_eq!(
            got,
            vec![
                ("lib.b".to_string(), fresh(b.clone())),
                ("vendor.x%y".to_string(), fresh(b.clone()))
            ]
        );
        // A segment must be written as `encode_component` writes it, and hold no `.`, so that
        // no path aliases another mount.
        for (from, to) in [("libs/lib", "libs/%6Cib"), ("libs/lib/b", "libs/lib%2Eb")] {
            std::fs::rename(out.join(from), out.join(to)).unwrap();
            assert_eq!(
                read_mounts(&out).unwrap_err()[0].code,
                "import.bad_path",
                "{to}"
            );
            std::fs::rename(out.join(to), out.join(from)).unwrap();
        }
        // A bundle directly in `libs/` would be mounted at the empty name.
        let bare = root.join("bare");
        write_tree(&[], &[], &[], &bare, &|tmp| {
            write_bundle_into(&b, &tmp.join(MOUNTS))
        })
        .unwrap();
        assert_eq!(read_mounts(&bare).unwrap_err()[0].code, "import.bad_path");
        // An export with no `libs/` has no mounts, and a re-export over one is allowed.
        assert!(read_mounts(root).unwrap().is_empty());
        write_tree(&[], &[], &[], &out, &|_| Ok(())).unwrap();
        assert!(read_mounts(&out).unwrap().is_empty());
    }

    #[test]
    fn mounts_whose_paths_differ_only_by_case_collide() {
        let check = |ms: &[&str]| {
            let ms: Vec<String> = ms.iter().map(|m| m.to_string()).collect();
            check_mount_collisions(&ms)
        };
        assert_eq!(
            check(&["lib.geo", "lib.geo2", "vendor.geo", "lib.x%y"]),
            Ok(())
        );
        for pair in [
            ["lib.geo", "lib.Geo"],
            ["lib.Geo.x", "lib.geo"],
            ["lib.geo", "LIB.geo.x.y"],
        ] {
            let d = check(&pair).unwrap_err();
            assert_eq!(d[0].code, "export.path_collision", "{pair:?}");
            assert!(
                d[0].message.contains(pair[0]) && d[0].message.contains(pair[1]),
                "{}",
                d[0].message
            );
        }
    }

    #[test]
    fn crlf_sidecars_import() {
        let tmp = temp("crlf");
        let root = tmp.path();
        let dir = root.join("src");
        let sources = vec![src(Kind::Term, "f", "(def f 1)")];
        let notes = vec![NoteSet {
            kind: Kind::Term,
            name: "f".into(),
            notes: vec![note(1, "one\ntwo"), note(2, "three")],
        }];
        write_tree(&sources, &[], &[], &dir, &|_| Ok(())).unwrap();
        let lf = render_notes(&notes[0].notes);
        std::fs::create_dir_all(dir.join("docs/terms")).unwrap();
        std::fs::write(dir.join("docs/terms/f.md"), lf.replace('\n', "\r\n")).unwrap();
        assert_eq!(read_notes(&dir, &sources), Ok(notes));
    }

    #[test]
    fn notes_read_back_in_name_order_not_file_order() {
        // `x-y.md` sorts before `x.md` as a file name, but `x` before `x-y` as a name.
        let tmp = temp("note_order");
        let dir = tmp.path().join("src");
        let sources = vec![
            src(Kind::Term, "x", "(def x 1)"),
            src(Kind::Term, "x-y", "(def x-y 2)"),
        ];
        let notes = vec![
            NoteSet {
                kind: Kind::Term,
                name: "x".into(),
                notes: vec![note(1, "ex")],
            },
            NoteSet {
                kind: Kind::Term,
                name: "x-y".into(),
                notes: vec![note(2, "ex why")],
            },
        ];
        write_tree(&sources, &notes, &[], &dir, &|_| Ok(())).unwrap();
        let back = read_tree(&dir).unwrap();
        assert_eq!(read_notes(&dir, &back), Ok(notes));
    }
}
