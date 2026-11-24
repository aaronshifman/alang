//! Libraries (namespaces spec §5): bundles, the `libs` table, install, upgrade and removal.

use rusqlite::{Connection, params};

use alang_syntax::Diagnostic;

use crate::codebase::{Codebase, Source};
use crate::db::{DbResult, Kind, hash_of, internal, names};
use crate::hash::Hash;
use crate::notes::NoteSet;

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

#[cfg(test)]
mod tests {
    use super::*;

    fn h(b: u8) -> Hash {
        Hash([b; 32])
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
