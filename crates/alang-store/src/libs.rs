//! Libraries (namespaces spec §5): bundles, the `libs` table, install, upgrade and removal.

use std::collections::BTreeSet;

use rusqlite::{Connection, params};

use alang_syntax::{Diagnostic, Form};

use crate::codebase::{Codebase, Source, stored_form};
use crate::db::{DbResult, Kind, hash_of, internal, names, todos};
use crate::hash::Hash;
use crate::notes::NoteSet;
use crate::props::{spec_form, spec_target, stored_prop_form};
use crate::resolve::{Scope, display_source, read_back, relativize};
use crate::view::load_view;

/// One row of `libs`: a library mounted at `mount`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lib {
    pub mount: String,
    pub name: String,
    pub version: String,
    pub state: Hash,
    /// Where it came from: a path, or `builtin`.
    pub source: String,
}

/// A direct dependency in a manifest: bundled at `lib/<key>/`, mounted at `<mount>.lib.<key>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepEntry {
    pub key: String,
    pub version: String,
    pub state: Hash,
}

/// `lib.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub name: String,
    pub version: String,
    pub state: Hash,
    /// Sorted by key.
    pub deps: Vec<DepEntry>,
}

/// A bundle in memory: its manifest, its sources with names relative to the library root (as
/// `alang export` writes them), its notes (relative names), and its dependencies by key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bundle {
    pub manifest: Manifest,
    pub sources: Vec<Source>,
    pub notes: Vec<NoteSet>,
    pub deps: Vec<(String, Bundle)>,
}

pub(crate) fn bad_bundle(why: impl Into<String>) -> Diagnostic {
    Diagnostic::new("lib.bad_bundle", why.into())
        .hint("a bundle is a directory written by `alang lib pack`")
}

fn quote(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn unquote(v: &str) -> Option<String> {
    let inner = v.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut it = inner.chars();
    while let Some(c) = it.next() {
        match c {
            '\\' => match it.next()? {
                c @ ('"' | '\\') => out.push(c),
                _ => return None,
            },
            '"' => return None,
            c => out.push(c),
        }
    }
    Some(out)
}

impl Manifest {
    pub fn render(&self) -> String {
        let mut out = format!(
            "name = {}\nversion = {}\nstate = \"{}\"\n",
            quote(&self.name),
            quote(&self.version),
            self.state
        );
        for d in &self.deps {
            out.push_str(&format!(
                "\n[deps.{}]\nversion = {}\nstate = \"{}\"\n",
                d.key,
                quote(&d.version),
                d.state
            ));
        }
        out
    }

    /// Parses the subset of TOML that `render` writes (plan D14).
    pub fn parse(text: &str) -> Result<Manifest, Diagnostic> {
        // (section, key) -> value; section "" is the top.
        let mut sections: Vec<(String, Vec<(String, String)>)> = vec![(String::new(), Vec::new())];
        for (i, raw) in text.lines().enumerate() {
            let line = raw.trim();
            let bad = || bad_bundle(format!("`lib.toml` line {}: cannot read `{raw}`", i + 1));
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some(h) = line
                .strip_prefix("[deps.")
                .and_then(|h| h.strip_suffix(']'))
            {
                if !(alang_syntax::segments(h).len() == 1 && alang_syntax::is_valid_symbol(h))
                    || sections.iter().any(|(s, _)| s == h)
                {
                    return Err(bad());
                }
                sections.push((h.to_string(), Vec::new()));
                continue;
            }
            let (k, v) = line.split_once('=').ok_or_else(bad)?;
            let (k, v) = (k.trim(), unquote(v.trim()).ok_or_else(bad)?);
            let cur = &mut sections.last_mut().expect("never empty").1;
            if cur.iter().any(|(ck, _)| ck == k) {
                return Err(bad());
            }
            cur.push((k.to_string(), v));
        }
        let take = |sec: &[(String, String)],
                    want: &[&str],
                    at: &str|
         -> Result<Vec<String>, Diagnostic> {
            if sec.len() != want.len() {
                return Err(bad_bundle(format!(
                    "`lib.toml` {at} must have exactly {}",
                    want.join(", ")
                )));
            }
            want.iter()
                .map(|w| {
                    sec.iter()
                        .find(|(k, _)| k == w)
                        .map(|(_, v)| v.clone())
                        .ok_or_else(|| bad_bundle(format!("`lib.toml` {at} has no `{w}`")))
                })
                .collect()
        };
        let state = |s: &str, at: &str| {
            Hash::from_hex(s)
                .ok_or_else(|| bad_bundle(format!("`lib.toml` {at}: `state` is not a hash")))
        };
        let top = take(&sections[0].1, &["name", "version", "state"], "top")?;
        let mut deps = Vec::new();
        for (key, sec) in &sections[1..] {
            let at = format!("[deps.{key}]");
            let v = take(sec, &["version", "state"], &at)?;
            deps.push(DepEntry {
                key: key.clone(),
                version: v[0].clone(),
                state: state(&v[1], &at)?,
            });
        }
        deps.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(Manifest {
            name: top[0].clone(),
            version: top[1].clone(),
            state: state(&top[2], "top")?,
            deps,
        })
    }
}

/// `name` relative to `ns`: `ns.x` → `x`; `None` when `name` isn't under `ns`. For a spec row
/// (`target/prop`), the target decides.
pub(crate) fn relative<'n>(ns: &str, name: &'n str) -> Option<&'n str> {
    name.strip_prefix(ns)?.strip_prefix('.')
}

/// Whether `name` lies in the namespace `ns` (at any depth).
pub(crate) fn under(ns: &str, name: &str) -> bool {
    relative(ns, name).is_some()
}

/// The state hash of the names under `ns`, excluding `ns.lib.` (plan D15).
pub(crate) fn state_of(conn: &Connection, ns: &str) -> DbResult<Hash> {
    let nested = format!("{ns}.lib");
    let mut entries: Vec<(&'static str, String, Hash, u32)> = Vec::new();
    for kind in Kind::ALL {
        for (n, m) in names(conn, kind)? {
            if let Some(r) = relative(ns, &n)
                && !under(&nested, &n)
            {
                entries.push((kind.as_str(), r.to_string(), m.hash, m.idx));
            }
        }
    }
    entries.sort();
    let mut h = blake3::Hasher::new();
    for (k, n, hash, idx) in &entries {
        h.update(k.as_bytes());
        h.update(&[0]);
        h.update(n.as_bytes());
        h.update(&[0]);
        h.update(&hash.0);
        h.update(&idx.to_le_bytes());
    }
    Ok(Hash(*h.finalize().as_bytes()))
}

pub(crate) fn all_libs(conn: &Connection) -> DbResult<Vec<Lib>> {
    let mut st = conn
        .prepare("SELECT mount, name, version, state, source FROM libs ORDER BY mount")
        .map_err(internal)?;
    let rows = st
        .query_map([], |r| {
            let state: Vec<u8> = r.get(3)?;
            Ok((r.get(0)?, r.get(1)?, r.get(2)?, state, r.get(4)?))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (mount, name, version, state, source): (String, String, String, Vec<u8>, String) =
            row.map_err(internal)?;
        let state = hash_of(state)?;
        out.push(Lib {
            mount,
            name,
            version,
            state,
            source,
        });
    }
    Ok(out)
}

#[expect(dead_code, reason = "used by install/remove from Task 4")]
pub(crate) fn insert_lib(conn: &Connection, l: &Lib) -> DbResult<()> {
    conn.execute(
        "INSERT INTO libs (mount, name, version, state, source) VALUES (?1, ?2, ?3, ?4, ?5)",
        params![l.mount, l.name, l.version, &l.state.0[..], l.source],
    )
    .map_err(internal)?;
    Ok(())
}

/// Deletes the row of `mount` and of every mount nested in it.
#[expect(dead_code, reason = "used by install/remove from Task 4")]
pub(crate) fn delete_libs(conn: &Connection, mount: &str) -> DbResult<()> {
    conn.execute(
        "DELETE FROM libs WHERE mount = ?1 OR substr(mount, 1, length(?1) + 1) = ?1 || '.'",
        params![mount],
    )
    .map_err(internal)?;
    Ok(())
}

impl Codebase {
    /// Every mounted library, by mount.
    pub fn libs(&self) -> Result<Vec<Lib>, Diagnostic> {
        all_libs(&self.conn)
    }

    /// The state hash of the names under `ns` (plan D15).
    pub fn state_hash(&self, ns: &str) -> Result<Hash, Diagnostic> {
        state_of(&self.conn, ns)
    }
}

/// Refuses unless `ns` is a valid namespace (the rules `rename_namespace` uses).
pub(crate) fn check_namespace(ns: &str) -> Result<(), Diagnostic> {
    let atomic_dotted = alang_syntax::segments(ns).len() == 1 && ns.contains('.');
    if ns.is_empty()
        || ns.contains('#')
        || ns.contains('/')
        || atomic_dotted
        || !alang_syntax::is_valid_symbol(ns)
    {
        return Err(Diagnostic::new(
            "store.invalid_name",
            format!("`{ns}` is not a valid namespace"),
        )
        .hint(
            "a namespace is one or more non-empty segments separated by `.`, without `#` or `/`",
        ));
    }
    Ok(())
}

/// Refuses a manifest name or version that `lib.toml` can't hold (plan D14): the name is one
/// valid segment, the version is non-empty with no control characters.
fn check_manifest_text(name: &str, version: &str) -> Result<(), Diagnostic> {
    // `#` and `/` too, since the default mount `lib.NAME` must be a valid namespace.
    if name.contains('#')
        || name.contains('/')
        || !(alang_syntax::segments(name).len() == 1 && alang_syntax::is_valid_symbol(name))
    {
        return Err(bad_bundle(format!("`{name}` is not a valid library name"))
            .hint("a library name is one segment, without `.`, `#` or `/`"));
    }
    if version.is_empty() || version.chars().any(char::is_control) {
        return Err(bad_bundle(format!("`{version}` is not a valid version"))
            .hint("a version is non-empty text without control characters"));
    }
    Ok(())
}

/// Whether the printed `source` reads back to `want` against `scope` (the relative scope
/// install rebuilds), or why not: `code: message` of the first error, or the form it reads
/// back to.
pub(crate) fn reads_back(scope: &Scope, source: &str, want: &Form) -> Result<(), String> {
    let first = |ds: Vec<Diagnostic>| {
        ds.first().map_or_else(
            || "no reason given".to_string(),
            |d| format!("{}: {}", d.code, d.message),
        )
    };
    let back = read_back(scope, source).map_err(first)?;
    match back.as_slice() {
        [f] if f.to_sexpr().to_string() == want.to_sexpr().to_string() => Ok(()),
        [f] => Err(format!("it reads back as `{}`", f.to_sexpr())),
        _ => Err("it reads back as several forms".to_string()),
    }
}

impl Codebase {
    /// The bundle for namespace `ns` (plan D12): its names relative to `ns`, its notes, and the
    /// libraries mounted at `ns.lib.NAME` as nested bundles. `name` defaults to `ns`'s `libs`
    /// row's name or else its last segment, `version` to that row's version; with no version,
    /// `lib.bad_bundle`. Every reference must be to a name under `ns`, a builtin or a prelude
    /// name (`lib.external_ref`); names under `ns.lib.` must lie in mounts at `ns.lib.NAME`
    /// (`lib.bad_mount`); names under `ns` in todo give `export.todo_pending`.
    pub fn pack(
        &self,
        ns: &str,
        name: Option<&str>,
        version: Option<&str>,
    ) -> Result<Bundle, Vec<Diagnostic>> {
        let one = |d: Diagnostic| vec![d];
        check_namespace(ns).map_err(one)?;
        let libs = all_libs(&self.conn).map_err(one)?;
        let row = libs.iter().find(|l| l.mount == ns);
        let name = name
            .map(str::to_string)
            .or_else(|| row.map(|l| l.name.clone()))
            .unwrap_or_else(|| alang_syntax::last_segment(ns).to_string());
        let Some(version) = version
            .map(str::to_string)
            .or_else(|| row.map(|l| l.version.clone()))
        else {
            return Err(vec![
                bad_bundle(format!("packing `{ns}` needs a version")).hint("pass --version"),
            ]);
        };
        check_manifest_text(&name, &version).map_err(one)?;
        // Dependencies: mounts at exactly `ns.lib.<seg>`; nothing else under `ns.lib.`, and no
        // other mount under `ns` (those nested inside a dependency belong to it).
        let nested = format!("{ns}.lib");
        let deps: Vec<&Lib> = libs
            .iter()
            .filter(|l| relative(&nested, &l.mount).is_some_and(|r| !r.contains('.')))
            .collect();
        if let Some(stray) = libs.iter().find(|l| {
            under(ns, &l.mount)
                && !deps
                    .iter()
                    .any(|d| d.mount == l.mount || under(&d.mount, &l.mount))
        }) {
            return Err(vec![
                Diagnostic::new(
                    "lib.bad_mount",
                    format!(
                        "the library mounted at `{}` is inside `{ns}` but not at `{nested}.NAME`",
                        stray.mount
                    ),
                )
                .hint("a library's dependencies must be installed at NAMESPACE.lib.NAME"),
            ]);
        }
        let mut own: Vec<(Kind, String)> = Vec::new();
        for kind in Kind::ALL {
            for (n, _) in names(&self.conn, kind).map_err(one)? {
                let target = if kind == Kind::Spec {
                    spec_target(&n)
                } else {
                    n.as_str()
                };
                if !under(ns, target) {
                    continue;
                }
                if under(&nested, target) {
                    if !deps.iter().any(|l| under(&l.mount, target)) {
                        return Err(vec![
                            Diagnostic::new(
                                "lib.bad_mount",
                                format!(
                                    "`{n}` is under `{nested}` but in no library mounted at \
                                     `{nested}.NAME`"
                                ),
                            )
                            .hint(
                                "a library's dependencies must be installed at NAMESPACE.lib.NAME",
                            ),
                        ]);
                    }
                    continue;
                }
                own.push((kind, n));
            }
        }
        if own.is_empty() && deps.is_empty() {
            return Err(vec![Diagnostic::new(
                "store.not_found",
                format!("nothing is in the namespace `{ns}`"),
            )]);
        }
        let pending: Vec<String> = todos(&self.conn)
            .map_err(one)?
            .into_iter()
            .filter(|(_, n, _)| under(ns, n))
            .map(|(_, n, _)| format!("`{n}`"))
            .collect();
        if !pending.is_empty() {
            return Err(vec![
                Diagnostic::new(
                    "export.todo_pending",
                    format!("these names still need work: {}", pending.join(", ")),
                )
                .hint("fix or update them (see `todo`), then pack again"),
            ]);
        }
        let view = load_view(&self.conn, &[]).map_err(one)?;
        let full_scope = Scope::from_env(&view.env);
        let rel_scope = full_scope.relative_to(ns);
        let mut sources = Vec::new();
        let mut errs = Vec::new();
        let mut spec_targets: BTreeSet<&str> = BTreeSet::new();
        for (kind, n) in &own {
            let (shown, form) = match kind {
                Kind::Data | Kind::Term => (
                    n.as_str(),
                    Form::Top(stored_form(&self.conn, *kind, n).map_err(one)?),
                ),
                Kind::Law => (
                    n.as_str(),
                    stored_prop_form(&self.conn, *kind, n).map_err(one)?,
                ),
                Kind::Spec => {
                    let t = spec_target(n);
                    if !spec_targets.insert(t) {
                        continue;
                    }
                    let s = spec_form(&self.conn, t)
                        .map_err(one)?
                        .ok_or_else(|| vec![internal("a spec row without a spec")])?;
                    (t, Form::Spec(s))
                }
            };
            match relativize(&full_scope, ns, &form) {
                Ok(rel) => {
                    let rel_name = relative(ns, shown).expect("under ns").to_string();
                    let source = display_source(&rel_scope, &rel_name, &rel);
                    if let Err(why) = reads_back(&rel_scope, &source, &rel) {
                        errs.push(
                            Diagnostic::new(
                                "lib.unprintable",
                                format!(
                                    "`{shown}` can't be written so that it reads back the same \
                                     ({why})"
                                ),
                            )
                            .hint(
                                "rename so its `internal` names and the names it uses don't collide",
                            ),
                        );
                        continue;
                    }
                    sources.push(Source {
                        kind: *kind,
                        name: rel_name,
                        source,
                    });
                }
                Err(outside) => errs.push(
                    Diagnostic::new(
                        "lib.external_ref",
                        format!(
                            "`{shown}` refers to {}, outside `{ns}`",
                            outside
                                .iter()
                                .map(|o| format!("`{o}`"))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                    )
                    .hint(format!(
                        "a library may only use its own names, its dependencies (at \
                         {ns}.lib.NAME) and builtins"
                    )),
                ),
            }
        }
        if !errs.is_empty() {
            return Err(errs);
        }
        sources.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
        let mut notes = Vec::new();
        for set in self.all_notes_unfiltered().map_err(one)? {
            if !under(&nested, &set.name)
                && let Some(r) = relative(ns, &set.name)
            {
                notes.push(NoteSet {
                    name: r.to_string(),
                    ..set
                });
            }
        }
        let mut dep_bundles = Vec::new();
        let mut dep_entries = Vec::new();
        for l in deps {
            let key = relative(&nested, &l.mount)
                .expect("a dependency mount")
                .to_string();
            let b = self.pack(&l.mount, Some(&l.name), Some(&l.version))?;
            dep_entries.push(DepEntry {
                key: key.clone(),
                version: l.version.clone(),
                state: b.manifest.state,
            });
            dep_bundles.push((key, b));
        }
        Ok(Bundle {
            manifest: Manifest {
                name,
                version,
                state: state_of(&self.conn, ns).map_err(one)?,
                deps: dep_entries,
            },
            sources,
            notes,
            deps: dep_bundles,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(b: u8) -> Hash {
        Hash([b; 32])
    }

    /// `c` with `mylib` (one data type, terms, an internal helper, a spec, a law) using a
    /// dependency mounted at `mylib.lib.dep`.
    fn with_dep() -> Codebase {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace mylib.lib.dep)\n(def one 1)\n(def inc (fn (n) (+ n one)))")
            .unwrap();
        let state = state_of(&c.conn, "mylib.lib.dep").unwrap();
        c.conn
            .execute(
                "INSERT INTO libs (mount, name, version, state, source) VALUES (?1, ?2, ?3, ?4, ?5)",
                params!["mylib.lib.dep", "the-dep", "0.1.0", &state.0[..], "test"],
            )
            .unwrap();
        c.define("(namespace mylib.internal)\n(def dbl (fn (n) (* 2 n)))")
            .unwrap();
        c.define(
            "(namespace mylib)\n(data Box (MkBox Int))\n\
             (def unbox (fn (b) (match b ((MkBox n) n))))\n\
             (def twice (fn (n) (internal.dbl (lib.dep.inc n))))\n\
             (def one-box (MkBox lib.dep.one))\n\
             (spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))\n\
             (law unbox-box (fn (n) (eq (unbox (MkBox n)) n)))",
        )
        .unwrap();
        c
    }

    #[test]
    fn packed_sources_read_back_to_the_relativized_forms() {
        let c = with_dep();
        let b = c.pack("mylib", None, Some("1.0.0")).unwrap();
        let full = Scope::from_env(&load_view(&c.conn, &[]).unwrap().env);
        let rel = full.relative_to("mylib");
        assert_eq!(b.sources.len(), 7, "{:?}", b.sources);
        for s in &b.sources {
            let full_name = format!("mylib.{}", s.name);
            let stored = match s.kind {
                Kind::Data | Kind::Term => {
                    Form::Top(stored_form(&c.conn, s.kind, &full_name).unwrap())
                }
                Kind::Law => stored_prop_form(&c.conn, s.kind, &full_name).unwrap(),
                Kind::Spec => Form::Spec(spec_form(&c.conn, &full_name).unwrap().unwrap()),
            };
            let want = relativize(&full, "mylib", &stored).unwrap();
            assert_eq!(reads_back(&rel, &s.source, &want), Ok(()), "{}", s.source);
            assert!(!s.source.contains("mylib"), "{}", s.source);
        }
        // The dependency: a manifest entry and a nested bundle of its own.
        assert_eq!(b.manifest.deps.len(), 1);
        assert_eq!(b.manifest.deps[0].key, "dep");
        assert_eq!(b.manifest.deps[0].version, "0.1.0");
        assert_eq!(
            b.manifest.deps[0].state,
            state_of(&c.conn, "mylib.lib.dep").unwrap()
        );
        assert_eq!(b.deps.len(), 1);
        let (key, dep) = &b.deps[0];
        assert_eq!(key, "dep");
        assert_eq!(dep.manifest.name, "the-dep");
        let dep_names: Vec<&str> = dep.sources.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(dep_names, ["inc", "one"]);
        assert_eq!(dep.sources[0].source, "(def inc (fn (n) (+ n one)))");
        // The dependency's names stay out of the library's own state and sources.
        assert!(b.sources.iter().all(|s| !s.name.starts_with("lib.")));
    }

    fn mount(c: &Codebase, mount: &str, name: &str, version: &str) {
        let state = state_of(&c.conn, mount).unwrap();
        c.conn
            .execute(
                "INSERT INTO libs (mount, name, version, state, source) VALUES (?1, ?2, ?3, ?4, ?5)",
                params![mount, name, version, &state.0[..], "test"],
            )
            .unwrap();
    }

    #[test]
    fn packing_a_mount_takes_its_rows_name_and_version() {
        let c = with_dep();
        let b = c.pack("mylib.lib.dep", None, None).unwrap();
        assert_eq!(b.manifest.name, "the-dep");
        assert_eq!(b.manifest.version, "0.1.0");
        assert_eq!(
            b.manifest.state,
            state_of(&c.conn, "mylib.lib.dep").unwrap()
        );
    }

    #[test]
    fn mounts_under_the_namespace_must_be_at_lib_name() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace vendor)\n(def a 1)").unwrap();
        c.define("(namespace vendor.mylib2)\n(def b 2)").unwrap();
        mount(&c, "vendor.mylib2", "mylib2", "1");
        assert_eq!(
            c.pack("vendor", None, Some("1")).unwrap_err()[0].code,
            "lib.bad_mount"
        );
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace a.lib)\n(def own 1)").unwrap();
        c.define("(namespace a.lib.x)\n(def y 1)").unwrap();
        mount(&c, "a.lib.x", "x", "1");
        assert_eq!(
            c.pack("a.lib", None, Some("1")).unwrap_err()[0].code,
            "lib.bad_mount"
        );
        // A mount nested inside a dependency belongs to that dependency.
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace app)\n(def a 1)").unwrap();
        c.define("(namespace app.lib.d.lib.e)\n(def z 1)").unwrap();
        c.define("(namespace app.lib.d)\n(def y lib.e.z)").unwrap();
        mount(&c, "app.lib.d.lib.e", "e", "1");
        mount(&c, "app.lib.d", "d", "1");
        let b = c.pack("app", None, Some("1")).unwrap();
        assert_eq!(b.deps[0].1.deps[0].0, "e");
    }

    #[test]
    fn a_bundle_of_only_dependencies_packs() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace app.lib.d)\n(def y 1)").unwrap();
        mount(&c, "app.lib.d", "d", "1");
        let b = c.pack("app", None, Some("1")).unwrap();
        assert!(b.sources.is_empty());
        assert_eq!(b.deps.len(), 1);
        assert_eq!(b.manifest.deps[0].key, "d");
    }

    #[test]
    fn pack_refuses_names_and_versions_lib_toml_cannot_hold() {
        let c = with_dep();
        for (name, version) in [
            (Some("a.b"), "1"),
            (Some(""), "1"),
            (Some("a#b"), "1"),
            (Some("a/b"), "1"),
            (None, ""),
            (None, "1\n2"),
            (None, "1\t"),
        ] {
            assert_eq!(
                c.pack("mylib", name, Some(version)).unwrap_err()[0].code,
                "lib.bad_bundle",
                "{name:?} {version:?}"
            );
        }
        assert!(
            c.pack("mylib", Some("my-lib"), Some("1.0.0 \"beta\""))
                .is_ok()
        );
    }

    #[test]
    fn a_form_that_cannot_be_printed_to_read_back_is_refused() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace mylib)\n(def g 1)").unwrap();
        c.define("(namespace mylib.sub)\n(def g 2)").unwrap();
        c.define("(namespace mylib.sub.internal)\n(def h 3)")
            .unwrap();
        c.define("(namespace mylib.sub)\n(def f (+ internal.h mylib.g))")
            .unwrap();
        let ds = c.pack("mylib", None, Some("1")).unwrap_err();
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, "lib.unprintable");
        assert!(
            ds[0].message.starts_with("`mylib.sub.f` can't be written"),
            "{}",
            ds[0].message
        );
    }

    #[test]
    fn relativize_strips_the_root_and_keeps_locals_and_builtins() {
        let c = with_dep();
        let full = Scope::from_env(&load_view(&c.conn, &[]).unwrap().env);
        let f = alang_syntax::parse_forms(
            "(def mylib.f (fn (mylib) (Some (+ mylib (mylib.lib.dep.inc 1)))))",
        )
        .unwrap()
        .remove(0);
        assert_eq!(
            relativize(&full, "mylib", &f)
                .unwrap()
                .to_sexpr()
                .to_string(),
            "(def f (fn (mylib) (Some (+ mylib (lib.dep.inc 1)))))"
        );
        let g = alang_syntax::parse_forms("(def mylib.g (fn (x) (other.h (elsewhere x))))")
            .unwrap()
            .remove(0);
        assert_eq!(
            relativize(&full, "mylib", &g).unwrap_err(),
            ["other.h", "elsewhere"]
        );
    }

    #[test]
    fn manifests_render_and_parse_back() {
        let m = Manifest {
            name: "app".into(),
            version: "1.2.0".into(),
            state: h(0xab),
            deps: vec![
                DepEntry {
                    key: "parsec".into(),
                    version: "0.3.0".into(),
                    state: h(1),
                },
                DepEntry {
                    key: "std".into(),
                    version: "0.1.0".into(),
                    state: h(2),
                },
            ],
        };
        let text = m.render();
        assert!(
            text.starts_with("name = \"app\"\nversion = \"1.2.0\"\nstate = \""),
            "{text}"
        );
        assert!(
            text.contains("\n[deps.parsec]\nversion = \"0.3.0\"\n"),
            "{text}"
        );
        assert_eq!(Manifest::parse(&text), Ok(m));
    }

    #[test]
    fn bad_manifests_are_refused() {
        let st = "ab".repeat(32);
        for bad in [
            String::new(),
            "name = \"x\"\n".to_string(), // no version/state
            "name = \"x\"\nversion = \"1\"\nstate = \"zz\"\n".to_string(), // bad hex
            format!("name = x\nversion = \"1\"\nstate = \"{st}\"\n"), // unquoted
            format!("name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\nextra = \"y\"\n"),
            format!("name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps.p]\nversion = \"1\"\n"),
            format!("name = \"x\"\nname = \"y\"\nversion = \"1\"\nstate = \"{st}\"\n"),
            format!(
                "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps.a.b]\nversion = \"1\"\nstate = \"{st}\"\n"
            ),
            format!(
                "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps.]\nversion = \"1\"\nstate = \"{st}\"\n"
            ),
            format!(
                "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps.p]\nversion = \"1\"\nstate = \"{st}\"\n[deps.p]\nversion = \"1\"\nstate = \"{st}\"\n"
            ),
            format!("name = \"a\\nb\"\nversion = \"1\"\nstate = \"{st}\"\n"),
            format!("name = \"a\\tb\"\nversion = \"1\"\nstate = \"{st}\"\n"),
            format!("name = \"a\"b\"\nversion = \"1\"\nstate = \"{st}\"\n"),
        ] {
            assert!(Manifest::parse(&bad).is_err(), "{bad:?}");
        }
        let ok = format!("# a comment\n\nname = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n");
        assert!(Manifest::parse(&ok).is_ok());
    }

    #[test]
    fn quotes_and_backslashes_round_trip() {
        let m = Manifest {
            name: "a\"b\\c".into(),
            version: "1\\\"".into(),
            state: h(3),
            deps: vec![],
        };
        assert_eq!(Manifest::parse(&m.render()), Ok(m));
    }

    #[test]
    fn deps_parse_back_sorted() {
        let st = "ab".repeat(32);
        let text = format!(
            "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps.z]\nversion = \"1\"\nstate = \"{st}\"\n[deps.a]\nversion = \"2\"\nstate = \"{st}\"\n"
        );
        let keys: Vec<_> = Manifest::parse(&text)
            .unwrap()
            .deps
            .into_iter()
            .map(|d| d.key)
            .collect();
        assert_eq!(keys, ["a", "z"]);
    }
}
