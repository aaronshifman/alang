//! Libraries (namespaces spec §5): bundles, the `libs` table, install, upgrade and removal.

use std::collections::{BTreeMap, BTreeSet};

use rusqlite::{Connection, params};

use alang_syntax::{Diagnostic, Form};

use crate::codebase::{
    Codebase, Group, Moved, Source, TodoItem, add_todo, drop_unbound_laws, merge_moves, move_cap,
    propagate_reviving, recheck_dependents, stored_form, sync_conformances,
};
use crate::db::{DbResult, Kind, MemberRef, hash_of, internal, names, todos};
use crate::hash::Hash;
use crate::notes::NoteSet;
use crate::props::{spec_form, spec_target, stored_prop_form};
use crate::resolve::{
    NameKind, Resolver, Scope, batch_opaque, binder_names, display_source,
    qualify_binders_reserving, read_back, relativize,
};
use crate::view::load_view;
use crate::walk::{Site, map_form};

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
                // One segment, with no `.` at all: `segments` reads `.` and `.a` as one.
                if h.contains('.')
                    || !(alang_syntax::segments(h).len() == 1 && alang_syntax::is_valid_symbol(h))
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

/// A test for whether a name lies under any mounted library (for a spec row, pass its target).
pub(crate) fn mounted_filter(conn: &Connection) -> DbResult<impl Fn(&str) -> bool + use<>> {
    let mounts: Vec<String> = all_libs(conn)?.into_iter().map(|l| l.mount).collect();
    Ok(move |name: &str| mounts.iter().any(|m| under(m, name)))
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

pub(crate) fn insert_lib(conn: &Connection, l: &Lib) -> DbResult<()> {
    conn.execute(
        "INSERT INTO libs (mount, name, version, state, source) VALUES (?1, ?2, ?3, ?4, ?5)",
        params![l.mount, l.name, l.version, &l.state.0[..], l.source],
    )
    .map_err(internal)?;
    Ok(())
}

/// Deletes the row of `mount` and of every mount nested in it.
pub(crate) fn delete_libs(conn: &Connection, mount: &str) -> DbResult<()> {
    conn.execute(
        "DELETE FROM libs WHERE mount = ?1 OR substr(mount, 1, length(?1) + 1) = ?1 || '.'",
        params![mount],
    )
    .map_err(internal)?;
    Ok(())
}

/// The mount in `libs` that `name` lies under, if any. A spec row `target/prop` lies where its
/// target does. A name equal to a mount (`lib.mylib` itself) is not under it.
fn mount_in<'l>(libs: &'l [Lib], name: &str) -> Option<&'l str> {
    libs.iter()
        .map(|l| l.mount.as_str())
        .find(|m| under(m, name))
}

/// `lib.read_only` when `name` lies under a mount (plan D10).
///
/// Every name-level write calls this: `define` (a form's name, so a spec's target and a law's or
/// refines' name), `update`, `rename` (both names), notes, and locks. One consequence: adequacy
/// checking (`check --adequacy`) on library code fails with `lib.read_only`, because it mutates
/// through `update`.
pub(crate) fn refuse_read_only(conn: &Connection, name: &str) -> DbResult<()> {
    refuse_read_only_in(&all_libs(conn)?, name)
}

/// `refuse_read_only` against an already loaded list of mounts, for callers checking many names.
pub(crate) fn refuse_read_only_in(libs: &[Lib], name: &str) -> DbResult<()> {
    match mount_in(libs, name) {
        None => Ok(()),
        Some(m) => Err(Diagnostic::new(
            "lib.read_only",
            format!("`{name}` is in the library mounted at `{m}`, which is read-only"),
        )
        .at_path(&alang_syntax::AstPath::root(name))
        .hint(format!(
            "install a new version (`lib_upgrade` / `alang lib upgrade`), or run \
             `alang lib unmount --codebase <file> {m} --keep` to edit it in place"
        ))),
    }
}

/// `lib.read_only` when the namespace `ns` is a mount, lies under one, or contains one.
pub(crate) fn refuse_mount_overlap(conn: &Connection, ns: &str) -> DbResult<()> {
    match all_libs(conn)?
        .into_iter()
        .find(|l| l.mount == ns || under(ns, &l.mount) || under(&l.mount, ns))
    {
        None => Ok(()),
        Some(l) => Err(Diagnostic::new(
            "lib.read_only",
            format!(
                "the namespace `{ns}` overlaps the library mounted at `{}`",
                l.mount
            ),
        )
        .hint("libraries can't be moved; remove or unmount it first")),
    }
}

/// The row of the top-level mount `mount`: `lib.not_found` when nothing is mounted there,
/// `lib.read_only` when it is nested in another mount (plan D11).
pub(crate) fn top_level(conn: &Connection, mount: &str) -> DbResult<Lib> {
    let libs = all_libs(conn)?;
    let Some(row) = libs.iter().find(|l| l.mount == mount).cloned() else {
        return Err(Diagnostic::new(
            "lib.not_found",
            format!("no library is mounted at `{mount}`"),
        )
        .hint("list them with `libs`"));
    };
    if let Some(p) = libs.iter().find(|l| under(&l.mount, mount)) {
        return Err(Diagnostic::new(
            "lib.read_only",
            format!(
                "`{mount}` is a dependency of the library mounted at `{}`",
                p.mount
            ),
        )
        .hint(format!("act on `{}` instead", p.mount)));
    }
    Ok(row)
}

/// `resolve.reserved_name` when the library at `mount` (a top-level mount) holds, at or under
/// `scope`, a name that `resolve::reserved` refuses (one migrate kept, `install_trusted`):
/// `refused` says what goes wrong, and the hint says to upgrade the library, then `then`: to the
/// builtin bundle for std, else to a newer bundle of it. Names in a dependency mounted inside it
/// (`mount.lib.dep`) are named as such: upgrading the top-level library replaces them too.
fn refuse_reserved_in(
    conn: &Connection,
    mount: &str,
    scope: &str,
    refused: &str,
    then: &str,
) -> DbResult<()> {
    let reserved = crate::prelude::reserved_under(conn, scope)?;
    if reserved.is_empty() {
        return Ok(());
    }
    let libs = all_libs(conn)?;
    let is_std = libs.iter().any(|l| l.mount == mount && l.name == "std");
    let how = if is_std {
        format!("`alang lib upgrade --codebase <file> {mount} builtin`")
    } else {
        format!(
            "a newer bundle of that library: `alang lib upgrade --codebase <file> {mount} <bundle-dir>`"
        )
    };
    let mut deps = Vec::new();
    for d in libs.iter().filter(|d| under(mount, &d.mount)) {
        let narrowed = if d.mount == scope || under(scope, &d.mount) {
            d.mount.as_str()
        } else if under(&d.mount, scope) {
            scope
        } else {
            continue;
        };
        if !crate::prelude::reserved_under(conn, narrowed)?.is_empty() {
            deps.push(format!("`{}`", d.mount));
        }
    }
    let upgrade = if deps.is_empty() {
        format!("upgrade it first ({how})")
    } else {
        format!(
            "{} {} a dependency of `{mount}`, which only comes with it: upgrade the top-level \
             library `{mount}` first ({how})",
            deps.join(", "),
            if deps.len() == 1 { "is" } else { "are" }
        )
    };
    Err(Diagnostic::new(
        "resolve.reserved_name",
        format!("`{mount}` defines {}, {refused}", reserved.join(", ")),
    )
    .hint(format!("{upgrade}, then {then}")))
}

impl Codebase {
    /// `resolve.reserved_name` when a mounted library holds a name that ends in a built-in's
    /// (one migrate kept, `install_trusted`), so that what export or pack writes would not read
    /// back: installing a bundle reserves those names. With `ns`, only names at or under `ns`
    /// count (`lib pack`); without, every library's (`export`). Migrate's own export doesn't
    /// call it: its import re-installs trusted. Reads only.
    pub fn refuse_shadowed_library_names(
        &self,
        ns: Option<&str>,
        then: &str,
    ) -> Result<(), Diagnostic> {
        let libs = all_libs(&self.conn)?;
        let refused = "which would hide a built-in: importing or installing what this writes \
                       refuses it";
        for l in &libs {
            if libs.iter().any(|o| under(&o.mount, &l.mount)) {
                continue;
            }
            let scope = match ns {
                None => l.mount.as_str(),
                Some(ns) if ns == l.mount || under(&l.mount, ns) => ns,
                Some(ns) if under(ns, &l.mount) => l.mount.as_str(),
                Some(_) => continue,
            };
            refuse_reserved_in(&self.conn, &l.mount, scope, refused, then)?;
        }
        Ok(())
    }

    /// Stops treating the top-level mount `mount`, and the mounts nested in it, as libraries:
    /// their names stay, as ordinary editable names (namespaces spec §5.4).
    pub fn unmount(&mut self, mount: &str) -> Result<(), Diagnostic> {
        top_level(&self.conn, mount)?;
        // A library migrate kept may end names in a later built-in's (`install_trusted`): as the
        // user's they would hide it, which `define` refuses (`resolve::reserved`).
        refuse_reserved_in(
            &self.conn,
            mount,
            mount,
            "which would hide a built-in as your code",
            "unmount it",
        )?;
        // Its names now rank as a user's, which can move a type's canonical name (A1.5).
        self.atomically(|cb| {
            cb.watching_libs(|cb| delete_libs(&cb.conn, mount).map_err(|d| vec![d]))
        })
        .map_err(|mut ds| ds.remove(0))
    }

    /// Runs the library operation `f` under one via `Watch` over every current data type (L1,
    /// A1.4, A1.5). Install, upgrade, remove and unmount bind and unbind names under a mount
    /// and change which names are mounted, so a type can change meaning without changing its
    /// hash: its via functions are rebound (an upgrade that changes one), or its canonical
    /// name moves to or from a twin (a library's names rank after a user's, then by name).
    /// The watch is taken before any name is unbound, as an upgrade unbinds before it
    /// reinstalls, and compared once the `libs` rows are final. The batches `f` defines through
    /// `define` watch only the data members this watch does not cover (`lib_watch`). An
    /// invalid re-validation refuses the operation.
    pub(crate) fn watching_libs<R>(
        &mut self,
        f: impl FnOnce(&mut Codebase) -> Result<R, Vec<Diagnostic>>,
    ) -> Result<R, Vec<Diagnostic>> {
        let one = |d| vec![d];
        let data: Vec<MemberRef> = names(&self.conn, Kind::Data)
            .map_err(one)?
            .into_iter()
            .map(|(_, m)| m)
            .collect();
        let watch =
            crate::via::Watch::before(&self.conn, data.iter().copied(), &[]).map_err(one)?;
        let outer = self.lib_watch.replace(data.into_iter().collect());
        // Restored even on a panic, which `atomically` passes on to a caller that may go on.
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self)));
        self.lib_watch = outer;
        let r = r.unwrap_or_else(|p| std::panic::resume_unwind(p))?;
        watch.after(&self.conn).map_err(one)?;
        Ok(r)
    }
}

/// A library name whose member changed in an upgrade.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Changed {
    pub kind: Kind,
    /// The full name.
    pub name: String,
    /// A definition's canonical type. For a data type, only its head (`(List a)`), so a change
    /// to its constructors shows the same text on both sides.
    pub old_type: String,
    pub new_type: String,
}

/// What an upgrade did (or, in a dry run, would do), with full names (namespaces spec §5.5).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Upgrade {
    /// Library names (nested mounts' included) bound to a different member.
    pub changed: Vec<Changed>,
    pub added: Vec<(Kind, String)>,
    pub removed: Vec<(Kind, String)>,
    /// Dependents outside every mount that moved to the new members.
    pub moved: Vec<Moved>,
    /// Dependents outside every mount that need work: `lib.upgraded: …` or `lib.removed: …`.
    pub todo: Vec<TodoItem>,
    /// Dependents outside every mount whose `lib.removed` todo entry for this mount is gone
    /// after the upgrade (typically because it brought the name back and they check again),
    /// sorted.
    pub cleared: Vec<(Kind, String)>,
}

type Snapshot = BTreeMap<(Kind, String), (MemberRef, String)>;

/// Removes the conformance rows (and pending rows) to each effect under `mount` (just installed
/// or upgraded) that is left with no laws (AM3), as `update` of the effect would. The install
/// itself syncs the effects its bundle gives laws, so only these are left; the library's own
/// handlers have no rows for them (`conforms.no_laws`). Locked rows drift.
fn sync_mount_conformances(
    conn: &Connection,
    mount: &str,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> Result<(), Vec<Diagnostic>> {
    let one = |d| vec![d];
    let effects: BTreeSet<String> = crate::laws::conformance_rows(conn)
        .map_err(one)?
        .into_iter()
        .map(|(_, _, c)| c.effect)
        .chain(
            crate::laws::pending_conformances(conn)
                .map_err(one)?
                .into_iter()
                .map(|(_, e)| e),
        )
        .filter(|e| under(mount, e))
        .collect();
    for e in effects {
        let bound = crate::db::get_name(conn, Kind::Effect, &e)
            .map_err(one)?
            .is_some();
        if bound && crate::laws::laws_of(conn, &e).map_err(one)?.is_empty() {
            moved.extend(sync_conformances(conn, &e, false, true, todo)?);
        }
    }
    drop_unbound_laws(conn, moved, todo)
}

/// Every current name under `mount` with its member and its type text.
fn snapshot(cb: &Codebase, mount: &str) -> DbResult<Snapshot> {
    let view = load_view(&cb.conn, &[])?;
    let mut out = BTreeMap::new();
    for kind in Kind::ALL {
        for (n, m) in names(&cb.conn, kind)? {
            if under(mount, &n) {
                // The note count is not needed, so it is not queried.
                let ty = cb
                    .item_with_notes(&view, m, kind, Some(n.clone()), 0)?
                    .type_text;
                out.insert((kind, n), (m, ty));
            }
        }
    }
    Ok(out)
}

/// Unbinds every name under `mount`, with its notes and todo rows, and deletes the `libs` rows
/// of `mount` and its nested mounts. Old members stay in the store. Refuses with `spec.locked`,
/// changing nothing, when any lock lies under `mount` (plan D20): a locked row never moves.
pub(crate) fn unbind_mount(conn: &Connection, mount: &str, cause: &str) -> DbResult<()> {
    for l in crate::locks::all_locks(conn)? {
        let target = if l.kind == Kind::Spec {
            spec_target(&l.name)
        } else {
            l.name.as_str()
        };
        if under(mount, target) {
            crate::locks::refuse_locked_rename(conn, l.kind, &l.name)?;
        }
    }
    for kind in Kind::ALL {
        for (name, _) in names(conn, kind)? {
            if under(mount, &name) {
                crate::db::set_name(conn, kind, &name, None, cause)?;
                crate::db::clear_todo(conn, kind, &name)?;
                crate::db::delete_notes(conn, kind, &name)?;
            }
        }
    }
    delete_libs(conn, mount)
}

/// A library name about to be unbound, as user code refers to it: its member, and the names a
/// stored form would mention it by (a definition's name; a data type's name and its
/// constructors').
#[derive(Debug, Clone)]
pub(crate) struct Mention {
    pub member: MemberRef,
    pub refs: Vec<(NameKind, String)>,
}

/// The `Mention` of the bound code name `(kind, name)` at member `m`. Call it while `name` is
/// still bound: a data type's constructors come from its stored form.
pub(crate) fn mention(
    conn: &Connection,
    kind: Kind,
    name: &str,
    m: MemberRef,
) -> DbResult<Mention> {
    let refs = match kind {
        Kind::Term => vec![(NameKind::Term, name.to_string())],
        // An effect's operations are terms (H4), named like constructors.
        Kind::Data | Kind::Effect => {
            let mut refs = vec![(NameKind::Type, name.to_string())];
            let form = Form::Top(stored_form(conn, kind, name)?);
            map_form(&form, &mut |site, n, _| {
                match site {
                    Site::CtorBinder(_) => refs.push((NameKind::Ctor, n.to_string())),
                    Site::OpBinder(_) => refs.push((NameKind::Term, n.to_string())),
                    _ => {}
                }
                Ok(n.to_string())
            })
            .map_err(|ds| internal(format!("a stored form does not walk: {ds:?}")))?;
            refs
        }
        // Code cannot name a property or an assumption.
        Kind::Spec | Kind::Law | Kind::Assumption => Vec::new(),
    };
    Ok(Mention { member: m, refs })
}

/// Whether `form` mentions one of `refs` at a definition, type or constructor site.
fn mentions(form: &Form, refs: &[(NameKind, String)]) -> DbResult<bool> {
    let mut hit = false;
    map_form(form, &mut |site, n, _| {
        let kind = match site {
            Site::Term => Some(NameKind::Term),
            Site::Type => Some(NameKind::Type),
            Site::Ctor => Some(NameKind::Ctor),
            _ => None,
        };
        hit |= kind.is_some_and(|k| refs.iter().any(|(rk, rn)| *rk == k && rn == n));
        Ok(n.to_string())
    })
    .map_err(|ds| internal(format!("a stored form does not walk: {ds:?}")))?;
    Ok(hit)
}

/// The current names outside every mount in `mounts` whose stored form names what `gone`
/// describes, among those bound to a member that depends directly on its member. By name, not
/// by member: groups are shared by hash, so code that uses another mount's copy of the same
/// member is not a user.
pub(crate) fn users_of(
    conn: &Connection,
    gone: &Mention,
    mounts: &[String],
) -> DbResult<Vec<(Kind, String)>> {
    let mut out = Vec::new();
    if gone.refs.is_empty() {
        return Ok(out);
    }
    for dep in crate::db::dependents(conn, gone.member)? {
        let Some(row) = crate::db::member(conn, dep)? else {
            continue;
        };
        for (n, r) in crate::db::names_pointing_to(conn, row.kind, &dep.hash)? {
            if r != dep
                || mounts.iter().any(|mt| under(mt, &n))
                || out.contains(&(row.kind, n.clone()))
            {
                continue;
            }
            let form = match row.kind {
                Kind::Data | Kind::Effect | Kind::Term => {
                    Form::Top(stored_form(conn, row.kind, &n)?)
                }
                Kind::Spec | Kind::Law | Kind::Assumption => stored_prop_form(conn, row.kind, &n)?,
            };
            if mentions(&form, &gone.refs)? {
                out.push((row.kind, n));
            }
        }
    }
    Ok(out)
}

/// The todo reason of a user of the `kind` name `name`, removed from the library at `mount`
/// (plan D9; the kind since F2).
fn removed_reason(kind: Kind, name: &str, mount: &str) -> String {
    format!(
        "lib.removed: {} `{name}` was removed from `{mount}`",
        kind.as_str()
    )
}

/// `removed_reason` as images written before F2 recorded it: without the kind. A later
/// upgrade or install still revives such entries.
fn legacy_removed_reason(name: &str, mount: &str) -> String {
    format!("lib.removed: `{name}` was removed from `{mount}`")
}

/// The todo entries of `conn` whose reason is a removal from `mount` (either spelling).
fn removal_entries(conn: &Connection, mount: &str) -> DbResult<BTreeSet<(Kind, String)>> {
    let from = format!(" was removed from `{mount}`");
    Ok(todos(conn)?
        .into_iter()
        .filter(|(_, _, r)| r.starts_with("lib.removed: ") && r.ends_with(&from))
        .map(|(k, n, _)| (k, n))
        .collect())
}

/// The entries of `before` that are no longer in todo at all.
fn cleared_since(
    conn: &Connection,
    before: BTreeSet<(Kind, String)>,
) -> DbResult<Vec<(Kind, String)>> {
    let now: BTreeSet<(Kind, String)> = todos(conn)?.into_iter().map(|(k, n, _)| (k, n)).collect();
    Ok(before.into_iter().filter(|e| !now.contains(e)).collect())
}

/// What `Codebase::revived` finds: groups to re-check, and old members with their new ones.
type Revived = (Vec<Group>, Vec<(MemberRef, MemberRef)>);

/// Every member `(kind, name)` was bound to when it was unbound.
fn unbound_members(conn: &Connection, kind: Kind, name: &str) -> DbResult<Vec<MemberRef>> {
    let mut out = Vec::new();
    for e in crate::db::log(conn, name)? {
        if let (Some(old), None) = (e.old, e.new)
            && e.kind == kind
            && !out.contains(&old)
        {
            out.push(old);
        }
    }
    Ok(out)
}

/// Sets the name, version and source of the rows of `mount` and its nested mounts to `b`'s.
fn retag(conn: &Connection, mount: &str, b: &Bundle, source: &str) -> DbResult<()> {
    conn.execute(
        "UPDATE libs SET name = ?2, version = ?3, source = ?4 WHERE mount = ?1",
        params![mount, b.manifest.name, b.manifest.version, source],
    )
    .map_err(internal)?;
    for (key, dep) in &b.deps {
        retag(conn, &format!("{mount}.lib.{key}"), dep, source)?;
    }
    Ok(())
}

impl Codebase {
    /// Moves the library at the top-level `mount` to bundle `b` (namespaces spec §5.5, plan D7):
    /// its names are swapped in place, and the code outside every mount that used a changed
    /// member is propagated as after an `update`. With `dry_run`, nothing is kept and only the
    /// report is returned. A bundle of another library (its manifest names another library than
    /// the mount's row) is refused with `lib.different_library`.
    ///
    /// A bundle at the mount's state, with its dependencies at theirs, changes no name and
    /// reports nothing; only the `libs` rows take its name, version and source (unless
    /// `dry_run`), so re-tagging identical content records the new version. Otherwise every
    /// name under the mount is unbound and bound again, unchanged ones included, so the name
    /// history gains entries for them too.
    pub fn upgrade(
        &mut self,
        mount: &str,
        b: &Bundle,
        source: &str,
        dry_run: bool,
    ) -> Result<Upgrade, Vec<Diagnostic>> {
        let one = |d| vec![d];
        check_bundle(b).map_err(one)?;
        let row = top_level(&self.conn, mount).map_err(one)?;
        if row.name != b.manifest.name {
            return Err(one(Diagnostic::new(
                "lib.different_library",
                format!(
                    "the bundle is the library `{}`, but `{mount}` holds `{}`",
                    b.manifest.name, row.name
                ),
            )
            .hint(format!(
                "install it at another mount, or remove `{mount}` first and then install it"
            ))));
        }
        if row.state == b.manifest.state && self.same_deps(mount, b).map_err(one)? {
            if !dry_run {
                self.atomically(|cb| retag(&cb.conn, mount, b, source).map_err(one))?;
            }
            return Ok(Upgrade::default());
        }
        if dry_run {
            return self
                .scratch(|cb| cb.upgrade_in(mount, b, source))
                .map_err(one)?;
        }
        self.atomically(|cb| cb.upgrade_in(mount, b, source))
    }

    /// `upgrade_names` under the library operations' via `Watch`.
    fn upgrade_in(
        &mut self,
        mount: &str,
        b: &Bundle,
        source: &str,
    ) -> Result<Upgrade, Vec<Diagnostic>> {
        self.watching_libs(|cb| cb.upgrade_names(mount, b, source))
    }

    /// Whether the mounts nested at `mount.lib.KEY` hold exactly `b`'s dependencies, at their
    /// states, recursively.
    fn same_deps(&self, mount: &str, b: &Bundle) -> DbResult<bool> {
        let libs = all_libs(&self.conn)?;
        let nested = format!("{mount}.lib");
        let have: Vec<&Lib> = libs
            .iter()
            .filter(|l| relative(&nested, &l.mount).is_some_and(|r| !r.contains('.')))
            .collect();
        if have.len() != b.deps.len() {
            return Ok(false);
        }
        for (key, dep) in &b.deps {
            let m = format!("{nested}.{key}");
            match have.iter().find(|l| l.mount == m) {
                Some(l) if l.state == dep.manifest.state && self.same_deps(&m, dep)? => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The users of code names an earlier upgrade removed from `mount` that `added` brings back:
    /// the todo entries whose reason is that removal's, as groups to re-check (each with the
    /// other names bound to its group, except those in todo for another reason), and every
    /// member such a name was unbound at mapped to its new one.
    fn revived(
        &self,
        mount: &str,
        added: &[(Kind, String)],
        new: &Snapshot,
        mounts: &[String],
    ) -> DbResult<Revived> {
        let mut reasons = BTreeSet::new();
        let mut renames = Vec::new();
        for (kind, n) in added {
            if kind.is_lockable() {
                continue;
            }
            reasons.insert(removed_reason(*kind, n, mount));
            reasons.insert(legacy_removed_reason(n, mount));
            let now = new[&(*kind, n.clone())].0;
            for was in unbound_members(&self.conn, *kind, n)? {
                if was != now {
                    renames.push((was, now));
                }
            }
        }
        let pending: BTreeMap<(Kind, String), String> = todos(&self.conn)?
            .into_iter()
            .map(|(k, n, r)| ((k, n), r))
            .collect();
        let mut groups: Vec<Group> = Vec::new();
        for ((kind, n), r) in &pending {
            if !reasons.contains(r) {
                continue;
            }
            let Some(m) = crate::db::get_name(&self.conn, *kind, n)? else {
                continue;
            };
            if groups
                .iter()
                .any(|(k, g)| k == kind && g.iter().any(|(_, gm)| gm.hash == m.hash))
            {
                continue;
            }
            let mut names = crate::db::names_pointing_to(&self.conn, *kind, &m.hash)?;
            names.retain(|(gn, _)| {
                !mounts.iter().any(|mt| under(mt, gn))
                    && pending
                        .get(&(*kind, gn.clone()))
                        .is_none_or(|gr| reasons.contains(gr))
            });
            groups.push((*kind, names));
        }
        Ok((groups, renames))
    }

    /// `upgrade` without its own savepoint: the caller's covers it, and must roll back on `Err`.
    fn upgrade_names(
        &mut self,
        mount: &str,
        b: &Bundle,
        source: &str,
    ) -> Result<Upgrade, Vec<Diagnostic>> {
        let one = |d| vec![d];
        let old = snapshot(self, mount).map_err(one)?;
        // What user code would call each code name, while the names are still bound.
        let mut gone = BTreeMap::new();
        for ((kind, n), (m, _)) in &old {
            if !kind.is_lockable() {
                gone.insert(
                    (*kind, n.clone()),
                    mention(&self.conn, *kind, n, *m).map_err(one)?,
                );
            }
        }
        let before = removal_entries(&self.conn, mount).map_err(one)?;
        unbind_mount(&self.conn, mount, "upgrade").map_err(one)?;
        self.install_at(b, mount, source, false)?;
        let new = snapshot(self, mount).map_err(one)?;
        let mut up = Upgrade::default();
        let mut moved = Vec::new();
        for ((kind, n), (om, oty)) in &old {
            match new.get(&(*kind, n.clone())) {
                None => up.removed.push((*kind, n.clone())),
                Some((nm, nty)) if nm != om => {
                    up.changed.push(Changed {
                        kind: *kind,
                        name: n.clone(),
                        old_type: oty.clone(),
                        new_type: nty.clone(),
                    });
                    // Properties and assumptions have no dependents.
                    if !kind.is_lockable() {
                        moved.push(Moved {
                            kind: *kind,
                            name: n.clone(),
                            old: Some(*om),
                            new: *nm,
                            old_type: None,
                            new_type: None,
                        });
                    }
                }
                Some(_) => {}
            }
        }
        up.added = new
            .keys()
            .filter(|k| !old.contains_key(*k))
            .cloned()
            .collect();
        let mounts: Vec<String> = all_libs(&self.conn)
            .map_err(one)?
            .into_iter()
            .map(|l| l.mount)
            .collect();
        let (revive, renames) = self.revived(mount, &up.added, &new, &mounts).map_err(one)?;
        let mut todo = Vec::new();
        let cap = move_cap(&self.conn).map_err(one)?;
        propagate_reviving(
            &self.conn, &mut moved, &mut todo, cap, &mounts, revive, &renames,
        )
        .map_err(one)?;
        // A dropped assumption about a definition that stayed: its users lose the claim (plan
        // A11). A changed or removed definition's users were handled above, and an assumption
        // kept or added is re-checked when the install defines it.
        let mut seeds = Vec::new();
        for ((kind, n), (om, _)) in &old {
            if *kind == Kind::Assumption && !new.contains_key(&(*kind, n.clone())) {
                let at = crate::assume::target(&self.conn, *om).map_err(one)?;
                if new.get(&(Kind::Term, n.clone())).map(|(m, _)| *m) == Some(at) {
                    seeds.push(at);
                }
            }
        }
        if !seeds.is_empty() {
            recheck_dependents(&self.conn, &seeds, &mut moved, &mut todo).map_err(one)?;
        }
        sync_mount_conformances(&self.conn, mount, &mut moved, &mut todo)?;
        for t in &mut todo {
            t.reason = format!("lib.upgraded: {}", t.reason);
            crate::db::set_todo(&self.conn, t.kind, &t.name, &t.reason).map_err(one)?;
        }
        for (kind, n) in &up.removed {
            if kind.is_lockable() {
                continue;
            }
            let g = &gone[&(*kind, n.clone())];
            let reason = removed_reason(*kind, n, mount);
            for (uk, un) in users_of(&self.conn, g, &mounts).map_err(one)? {
                add_todo(&self.conn, &mut todo, uk, &[(un, g.member)], &reason).map_err(one)?;
            }
        }
        up.moved = merge_moves(moved)
            .into_iter()
            .filter(|m| !under(mount, &m.name))
            .collect();
        up.todo = todo;
        up.cleared = cleared_since(&self.conn, before).map_err(one)?;
        Ok(up)
    }
}

impl Codebase {
    /// Every mounted library, by mount.
    pub fn libs(&self) -> Result<Vec<Lib>, Diagnostic> {
        all_libs(&self.conn)
    }

    /// A test for whether a name lies under any mounted library, as of now (for a spec row,
    /// pass its target).
    pub fn mounted(&self) -> Result<impl Fn(&str) -> bool + use<>, Diagnostic> {
        mounted_filter(&self.conn)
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

/// Refuses a bundle whose shape is wrong, recursively: a manifest name or version `lib.toml`
/// can't hold, nested bundles other than exactly the manifest's deps (D3), or a nested bundle
/// at another version or state than its entry names.
fn check_bundle(b: &Bundle) -> Result<(), Diagnostic> {
    check_manifest_text(&b.manifest.name, &b.manifest.version)?;
    let mut keys: Vec<&str> = b.deps.iter().map(|(k, _)| k.as_str()).collect();
    keys.sort_unstable();
    let mut want: Vec<&str> = b.manifest.deps.iter().map(|d| d.key.as_str()).collect();
    want.sort_unstable();
    if keys != want {
        return Err(bad_bundle(format!(
            "`{}` lists the dependencies {want:?} but bundles {keys:?}",
            b.manifest.name
        )));
    }
    for (key, dep) in &b.deps {
        let entry = b
            .manifest
            .deps
            .iter()
            .find(|d| &d.key == key)
            .expect("checked above");
        if dep.manifest.version != entry.version || dep.manifest.state != entry.state {
            return Err(bad_bundle(format!(
                "the bundled `{key}` is not the version `{}`'s manifest names",
                b.manifest.name
            )));
        }
        check_bundle(dep)?;
    }
    Ok(())
}

/// Whether the printed `source` reads back to `want` against `scope` (the relative scope
/// install rebuilds), or why not: `code: message` of the first error, or the form it reads
/// back to. `reserve` as in `read_back`.
pub(crate) fn reads_back(
    scope: &Scope,
    source: &str,
    want: &Form,
    reserve: bool,
) -> Result<(), String> {
    let first = |ds: Vec<Diagnostic>| {
        ds.first().map_or_else(
            || "no reason given".to_string(),
            |d| format!("{}: {}", d.code, d.message),
        )
    };
    let back = read_back(scope, source, reserve).map_err(first)?;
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
                Kind::Data | Kind::Effect | Kind::Term => (
                    n.as_str(),
                    Form::Top(stored_form(&self.conn, *kind, n).map_err(one)?),
                ),
                Kind::Law | Kind::Assumption => (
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
                    if let Err(why) = reads_back(&rel_scope, &source, &rel, row.is_none()) {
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
        // As the sources: reading a bundle's tree gives them in this order.
        notes.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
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

fn mount_taken(mount: &str, why: String) -> Diagnostic {
    Diagnostic::new(
        "lib.mount_taken",
        format!("cannot mount at `{mount}`: {why}"),
    )
    .hint("choose another mount with --as (`as`)")
}

/// Refuses a mount that isn't a valid namespace, overlaps another mount, has names under it, or
/// has locks under it, drifted ones whose row is gone included (plan D11, D20): a new library
/// must not adopt a human's approval.
fn check_mount(conn: &Connection, mount: &str) -> Result<(), Diagnostic> {
    check_namespace(mount)?;
    for l in all_libs(conn)? {
        if l.mount == mount || under(&l.mount, mount) || under(mount, &l.mount) {
            return Err(mount_taken(
                mount,
                format!("the library `{}` is mounted at `{}`", l.name, l.mount),
            ));
        }
    }
    for kind in Kind::ALL {
        if let Some((n, _)) = names(conn, kind)?
            .into_iter()
            .find(|(n, _)| under(mount, n))
        {
            return Err(mount_taken(
                mount,
                format!("`{n}` is already defined there"),
            ));
        }
    }
    for l in crate::locks::all_locks(conn)? {
        let target = if l.kind == Kind::Spec {
            spec_target(&l.name)
        } else {
            l.name.as_str()
        };
        if under(mount, target) {
            return Err(mount_taken(
                mount,
                format!("the {} `{}` is locked there", l.kind.as_str(), l.name),
            ));
        }
    }
    Ok(())
}

/// Parses the bundle's sources and resolves them in isolation (plan D6): against the bundle's
/// own names and the names already under `mount` (its dependencies), relative to `mount`, plus
/// builtins and prelude names. Then every library name, binders included, gets the `mount.`
/// prefix. Unless `reserve`, a name ending in a built-in's is kept (`resolve::reserved` is
/// skipped): for migrate's re-install of an image's own library (`install_trusted`), whose names
/// were legal when it was written. A library's own code then reaches its definition, as before.
fn isolated_forms(
    conn: &Connection,
    mount: &str,
    b: &Bundle,
    reserve: bool,
) -> Result<Vec<Form>, Vec<Diagnostic>> {
    isolated_forms_reserving(conn, mount, b, reserve).map_err(|ds| {
        ds.into_iter()
            .map(|d| {
                if d.code != "resolve.reserved_name" {
                    return d;
                }
                // Export and pack refuse a library that holds such a name
                // (`refuse_shadowed_library_names`), so this bundle was written by hand or by an
                // alang from before that check.
                d.hint(format!(
                    "most likely a built-in took this name after the library was written (export \
                     and pack refuse such a library, so this bundle was written by hand or by an \
                     older alang): upgrade the library in the image it comes from (migrate it \
                     first with this alang if an older one wrote it): `alang lib upgrade \
                     --codebase <file> {mount} builtin` for std, or a newer bundle; then export \
                     or pack it again"
                ))
            })
            .collect()
    })
}

fn isolated_forms_reserving(
    conn: &Connection,
    mount: &str,
    b: &Bundle,
    reserve: bool,
) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let mut batches = Vec::new();
    let mut errs = Vec::new();
    for s in &b.sources {
        match alang_syntax::parse_batch(&s.source) {
            Ok(batch) => {
                let ns = batch.directives.namespace.clone().unwrap_or_default();
                match qualify_binders_reserving(&ns, batch.forms, reserve) {
                    Ok(forms) => batches.push((batch.directives, forms)),
                    Err(ds) => errs.extend(ds),
                }
            }
            Err(ds) => errs.extend(ds),
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    // Every form's name (a spec's target, a law's or refines' name) must stay out of `lib.`:
    // that is where the dependencies are, already verified, and nothing may add to them.
    for (_, forms) in &batches {
        for f in forms {
            if under("lib", f.name()) {
                errs.push(bad_bundle(format!(
                    "the bundle defines `{}`, under `lib.`, which is for its dependencies",
                    f.name()
                )));
            }
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    let env = load_view(conn, &[]).map_err(|d| vec![d])?.env;
    let mut scope = Scope::from_env(&env).relative_to(mount);
    for (_, forms) in &batches {
        for (k, n) in binder_names(forms) {
            scope.add(k, n);
        }
    }
    let opaque: Vec<_> = batches
        .iter()
        .flat_map(|(d, forms)| batch_opaque(&scope, d, forms))
        .collect();
    scope.add_batch_opaque(opaque);
    let mut resolved = Vec::new();
    for (d, forms) in batches {
        match Resolver::new(&scope, &d).and_then(|r| r.resolve_refs(forms)) {
            Ok(fs) => resolved.extend(fs),
            Err(ds) => errs.extend(ds),
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    let prefix = |n: &str| alang_syntax::qualify(mount, n);
    let mut out = Vec::new();
    for f in &resolved {
        let form = f.name().to_string();
        // A spec's (or an assumption's) target is an existing name, not a new one (as in
        // `qualify_binders`); an effect law and a conforms name existing code too.
        let new_name = !matches!(
            f,
            Form::Spec(_) | Form::AssumeTotal(_) | Form::EffectLaw(_) | Form::Conforms(_)
        );
        let r = map_form(f, &mut |site, n, _| {
            let (kind, what) = match site {
                Site::Local => return Ok(n.to_string()),
                Site::DefBinder | Site::DataBinder | Site::CtorBinder(_) | Site::OpBinder(_) => {
                    let full = prefix(n);
                    if new_name && reserve {
                        let what = match site {
                            Site::DataBinder => "type",
                            Site::CtorBinder(_) => "constructor",
                            Site::OpBinder(_) => "operation",
                            _ => "definition",
                        };
                        crate::resolve::reserved(&full, what)?;
                    }
                    return Ok(full);
                }
                Site::Term => (NameKind::Term, "definition"),
                Site::Type => (NameKind::Type, "type"),
                Site::Ctor => (NameKind::Ctor, "constructor"),
            };
            if scope.is_named(kind, n) {
                Ok(prefix(n))
            } else if scope.is_fixed(kind, n) {
                Ok(n.to_string())
            } else {
                // Never left to bind to the image's own names when defined.
                Err(bad_bundle(format!(
                    "`{form}` refers to the {what} `{n}`, which is not in the bundle, its \
                     dependencies or the builtins"
                )))
            }
        });
        match r {
            Ok(f) => out.push(f),
            Err(ds) => errs.extend(ds),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// What `install_report` did: the rows added (outermost first), and for the users a forced
/// `lib remove` of the mount put in todo, which ones check again and which still need work.
/// Dependents re-pointed along the way (moves) are not listed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Installed {
    pub rows: Vec<Lib>,
    /// Dependents outside every mount whose `lib.removed` todo entry for this mount is gone
    /// after the install (typically because it brought the name back and they check again),
    /// sorted.
    pub cleared: Vec<(Kind, String)>,
    /// Revived dependents that still fail: `lib.installed: …`. Users of a name the install
    /// doesn't bring back are in neither list; they keep their `lib.removed: …` entry.
    pub todo: Vec<TodoItem>,
}

impl Codebase {
    /// Installs `b` at `mount` (default `lib.<name>`), its dependencies first at
    /// `mount.lib.<key>`, all or nothing (namespaces spec §5.3). Returns the rows it added,
    /// outermost first.
    pub fn install(
        &mut self,
        b: &Bundle,
        mount: Option<&str>,
        source: &str,
    ) -> Result<Vec<Lib>, Vec<Diagnostic>> {
        self.install_report(b, mount, source).map(|i| i.rows)
    }

    /// `install`, and then, as `upgrade` does, re-checks the users that a forced `lib remove`
    /// of this mount put in todo (`lib.removed: …`) against the names the install brings back
    /// (F2). Those that check again leave todo (`cleared`); those that still fail stay, with
    /// reason `lib.installed: …`; users of a name it doesn't bring back keep `lib.removed: …`. The bundle installed may be a different library or version from the
    /// one removed: the revived users are re-checked against what is now installed.
    pub fn install_report(
        &mut self,
        b: &Bundle,
        mount: Option<&str>,
        source: &str,
    ) -> Result<Installed, Vec<Diagnostic>> {
        let mount = match mount {
            Some(m) => m.to_string(),
            None => format!("lib.{}", b.manifest.name),
        };
        self.atomically(|cb| {
            cb.watching_libs(|cb| {
                let one = |d| vec![d];
                let before = removal_entries(&cb.conn, &mount).map_err(one)?;
                let rows = cb.install_at(b, &mount, source, false)?;
                let (mut moved, mut todo) = (Vec::new(), Vec::new());
                if !before.is_empty() {
                    let new = snapshot(cb, &mount).map_err(one)?;
                    let added: Vec<(Kind, String)> = new.keys().cloned().collect();
                    let mounts: Vec<String> = all_libs(&cb.conn)
                        .map_err(one)?
                        .into_iter()
                        .map(|l| l.mount)
                        .collect();
                    let (revive, renames) =
                        cb.revived(&mount, &added, &new, &mounts).map_err(one)?;
                    let cap = move_cap(&cb.conn).map_err(one)?;
                    propagate_reviving(
                        &cb.conn, &mut moved, &mut todo, cap, &mounts, revive, &renames,
                    )
                    .map_err(one)?;
                }
                // Conformances from before a forced removal to an effect now without laws go.
                sync_mount_conformances(&cb.conn, &mount, &mut moved, &mut todo)?;
                for t in &mut todo {
                    t.reason = format!("lib.installed: {}", t.reason);
                    crate::db::set_todo(&cb.conn, t.kind, &t.name, &t.reason).map_err(one)?;
                }
                let cleared = cleared_since(&cb.conn, before).map_err(one)?;
                Ok(Installed {
                    rows,
                    cleared,
                    todo,
                })
            })
        })
    }

    /// `install`, recomputing the bundle's state instead of verifying it: for `alang migrate`,
    /// whose bundles were packed under the old hashing (plan A15). Each `libs` row, the
    /// dependencies' included, records the state its contents hash to now.
    pub fn install_trusted(
        &mut self,
        b: &Bundle,
        mount: Option<&str>,
        source: &str,
    ) -> Result<Vec<Lib>, Vec<Diagnostic>> {
        let mount = match mount {
            Some(m) => m.to_string(),
            None => format!("lib.{}", b.manifest.name),
        };
        self.atomically(|cb| cb.watching_libs(|cb| cb.install_at(b, &mount, source, true)))
    }

    /// `install` without its own savepoint: the caller's covers it, and must roll back on `Err`.
    /// With `trust` (migrate's re-install of an image's own library), the manifest's state is not
    /// checked and a name ending in a built-in's is kept, here and in the dependencies.
    pub(crate) fn install_at(
        &mut self,
        b: &Bundle,
        mount: &str,
        source: &str,
        trust: bool,
    ) -> Result<Vec<Lib>, Vec<Diagnostic>> {
        let one = |d| vec![d];
        check_bundle(b).map_err(one)?;
        check_mount(&self.conn, mount).map_err(one)?;
        let mut nested = Vec::new();
        for (key, dep) in &b.deps {
            nested.extend(self.install_at(dep, &format!("{mount}.lib.{key}"), source, trust)?);
        }
        let forms = isolated_forms(&self.conn, mount, b, !trust)?;
        if !forms.is_empty() {
            self.define_or_split(forms)?;
        }
        if let Some(set) = b.notes.iter().find(|s| under("lib", &s.name)) {
            return Err(one(bad_bundle(format!(
                "the bundle has notes on `{}`, under `lib.`, which is for its dependencies",
                set.name
            ))));
        }
        for set in &b.notes {
            self.restore_notes(&NoteSet {
                name: alang_syntax::qualify(mount, &set.name),
                ..set.clone()
            })
            .map_err(one)?;
        }
        let state = state_of(&self.conn, mount).map_err(one)?;
        if !trust && state != b.manifest.state {
            return Err(one(Diagnostic::new(
                "lib.state_mismatch",
                format!(
                    "`{}` {}: lib.toml says state {}, but its contents hash to {state}",
                    b.manifest.name, b.manifest.version, b.manifest.state
                ),
            )
            .hint("the bundle was changed after packing, or it was packed by an older alang: re-pack it with this one")));
        }
        let row = Lib {
            mount: mount.to_string(),
            name: b.manifest.name.clone(),
            version: b.manifest.version.clone(),
            state,
            source: source.to_string(),
        };
        insert_lib(&self.conn, &row).map_err(one)?;
        let mut rows = vec![row];
        rows.extend(nested);
        Ok(rows)
    }

    /// How many groups the store holds, for tests and diagnostics.
    pub fn group_count(&self) -> Result<usize, Diagnostic> {
        self.conn
            .query_row("SELECT COUNT(*) FROM groups", [], |r| r.get::<_, i64>(0))
            .map(|n| n as usize)
            .map_err(internal)
    }
}

/// Which names `list` and `find_in` show (spec §7, plan D19).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Listing {
    pub prefix: String,
    pub namespace: Option<String>,
    pub include_libs: bool,
    /// List `internal` names wherever `prefix`/`namespace` reach them (DX1 `kinds`), not only inside
    /// their owner.
    pub internal: bool,
}

impl Listing {
    /// `self`, with `include_libs` set when `prefix` (or `needle`) names something under `lib.`:
    /// such a listing would otherwise show nothing (C6 spec §4, Q-5).
    pub fn implied(mut self, needle: &str) -> Listing {
        if needle.starts_with("lib.") || self.prefix.starts_with("lib.") {
            self.include_libs = true;
        }
        self
    }

    /// Whether the row `name` of `kind` is listed. A spec row is judged by its target.
    pub fn shows(&self, kind: Kind, name: &str) -> bool {
        let n = if kind == Kind::Spec {
            spec_target(name)
        } else {
            name
        };
        let ns = self.namespace.as_deref().unwrap_or("");
        // A probe name inside the given namespace, to ask whether it lies in a hidden region.
        let probe = format!("{ns}.x");
        name.starts_with(&self.prefix)
            && (ns.is_empty() || under(ns, n))
            && (!crate::resolve::transitive(n) || crate::resolve::transitive(&probe))
            && (self.internal || crate::resolve::visible(n, ns))
            && (!under("lib", n) || self.include_libs || under("lib", &probe))
    }
}

/// What `remove_lib` did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Removed {
    /// How many names were unbound.
    pub names: usize,
    pub todo: Vec<TodoItem>,
}

impl Codebase {
    /// Deletes the names under the top-level `mount` and its rows (namespaces spec §5.6).
    /// Refused with `lib.in_use` while code outside every mount uses them, unless `force`,
    /// which puts those users in todo instead. A refusal changes nothing.
    pub fn remove_lib(&mut self, mount: &str, force: bool) -> Result<Removed, Vec<Diagnostic>> {
        let one = |d| vec![d];
        top_level(&self.conn, mount).map_err(one)?;
        let mounts: Vec<String> = all_libs(&self.conn)
            .map_err(one)?
            .into_iter()
            .map(|l| l.mount)
            .collect();
        let mut count = 0;
        // (user kind, user name, removed kind, removed name, removed member)
        let mut users: Vec<(Kind, String, Kind, String, MemberRef)> = Vec::new();
        for kind in Kind::ALL {
            for (n, m) in names(&self.conn, kind).map_err(one)? {
                if !under(mount, &n) {
                    continue;
                }
                count += 1;
                // Code cannot name a property or an assumption.
                if kind.is_lockable() {
                    continue;
                }
                // Built while the name is still bound.
                let gone = mention(&self.conn, kind, &n, m).map_err(one)?;
                for (uk, un) in users_of(&self.conn, &gone, &mounts).map_err(one)? {
                    users.push((uk, un, kind, n.clone(), m));
                }
            }
        }
        if !users.is_empty() && !force {
            let mut shown: Vec<String> = users.iter().map(|u| format!("`{}`", u.1)).collect();
            shown.sort();
            shown.dedup();
            return Err(one(Diagnostic::new(
                "lib.in_use",
                format!("{} use the library at `{mount}`", shown.join(", ")),
            )
            .hint("change them first, or remove with force (they go to todo)")));
        }
        self.atomically(|cb| {
            cb.watching_libs(|cb| {
                unbind_mount(&cb.conn, mount, "lib remove").map_err(one)?;
                let mut todo = Vec::new();
                for (uk, un, kind, n, m) in users {
                    let reason = removed_reason(kind, &n, mount);
                    add_todo(&cb.conn, &mut todo, uk, &[(un, m)], &reason).map_err(one)?;
                }
                Ok(Removed { names: count, todo })
            })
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
        mount(&c, "mylib.lib.dep", "the-dep", "0.1.0");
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
                Kind::Data | Kind::Effect | Kind::Term => {
                    Form::Top(stored_form(&c.conn, s.kind, &full_name).unwrap())
                }
                Kind::Law | Kind::Assumption => {
                    stored_prop_form(&c.conn, s.kind, &full_name).unwrap()
                }
                Kind::Spec => Form::Spec(spec_form(&c.conn, &full_name).unwrap().unwrap()),
            };
            let want = relativize(&full, "mylib", &stored).unwrap();
            assert_eq!(
                reads_back(&rel, &s.source, &want, true),
                Ok(()),
                "{}",
                s.source
            );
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

    /// A todo entry with the pre-F2 reason spelling (no kind) is still revived, and cleared,
    /// by reinstalling the library (F2).
    #[test]
    fn a_reinstall_clears_a_legacy_removal_reason() {
        let b = with_dep().pack("mylib", None, Some("1.0.0")).unwrap();
        let mut c = Codebase::open_in_memory().unwrap();
        c.install(&b, None, "t").unwrap();
        c.define("(def user (fn (b) (lib.mylib.unbox b)))").unwrap();
        let r = c.remove_lib("lib.mylib", true).unwrap();
        assert!(r.todo.iter().any(|t| t.name == "user"), "{r:?}");
        let legacy = legacy_removed_reason("lib.mylib.unbox", "lib.mylib");
        let n = c
            .conn
            .execute(
                "UPDATE todo SET reason = ?1 WHERE name = 'user'",
                params![legacy],
            )
            .unwrap();
        assert_eq!(n, 1);
        assert_eq!(
            removal_entries(&c.conn, "lib.mylib").unwrap(),
            BTreeSet::from([(Kind::Term, "user".to_string())])
        );
        let i = c.install_report(&b, None, "t").unwrap();
        assert_eq!(i.cleared, vec![(Kind::Term, "user".to_string())]);
        assert!(i.todo.is_empty(), "{i:?}");
        assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    }

    fn mount(c: &Codebase, mount: &str, name: &str, version: &str) {
        let row = Lib {
            mount: mount.to_string(),
            name: name.to_string(),
            version: version.to_string(),
            state: state_of(&c.conn, mount).unwrap(),
            source: "test".to_string(),
        };
        insert_lib(&c.conn, &row).unwrap();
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

    /// D20: a lock under the mount refuses it, even a drifted one whose row is gone, so a new
    /// library never adopts a human's approval.
    #[test]
    fn a_drifted_lock_under_the_mount_refuses_it() {
        let mut dev = Codebase::open_in_memory().unwrap();
        dev.define("(namespace x)\n(def id (fn (n) n))").unwrap();
        let b = dev.pack("x", None, Some("1")).unwrap();
        for (lock, sources) in [
            ("lib.x.l", "(namespace lib.x)\n(law l (fn (n) (eq n n)))"),
            (
                "lib.x.id",
                "(namespace lib.x)\n(def id (fn (n) n))\n\
                 (spec id : (-> Int Int) (prop same (fn (n) (eq (id n) n))))",
            ),
        ] {
            let mut c = Codebase::open_in_memory().unwrap();
            c.define(sources).unwrap();
            c.lock(lock).unwrap();
            // Strand the lock: its row (and every name under `lib.x`) is gone.
            c.conn
                .execute("DELETE FROM names WHERE substr(name, 1, 6) = 'lib.x.'", [])
                .unwrap();
            assert!(c.ls("lib.x").unwrap().is_empty());
            assert!(
                c.locks()
                    .unwrap()
                    .iter()
                    .all(|l| l.state == crate::LockState::Drifted)
            );
            let ds = c.install(&b, Some("lib.x"), "t").unwrap_err();
            assert_eq!(ds[0].code, "lib.mount_taken", "{ds:?}");
            assert!(ds[0].message.contains("locked"), "{}", ds[0].message);
            assert!(c.libs().unwrap().is_empty());
            // Elsewhere is fine.
            c.install(&b, Some("lib.y"), "t").unwrap();
        }
    }

    /// D20: an upgrade refuses, all or nothing, when a lock lies under the mount (only possible
    /// after `unmount`, a lock, and the row put back, or by hand).
    #[test]
    fn an_upgrade_refuses_a_lock_under_the_mount() {
        let pack = |body: &str| {
            let mut dev = Codebase::open_in_memory().unwrap();
            dev.define(&format!(
                "(namespace x)\n(def id (fn (n) {body}))\n(law l (fn (n) (eq (id n) n)))\n\
                 (spec id : (-> Int Int) (prop same (fn (n) (eq (id n) n))))"
            ))
            .unwrap();
            dev.pack("x", None, Some("1")).unwrap()
        };
        let v2 = pack("(+ n 0)");
        for lock in ["lib.x.l", "lib.x.id"] {
            let mut c = Codebase::open_in_memory().unwrap();
            c.install(&pack("n"), None, "t").unwrap();
            c.unmount("lib.x").unwrap();
            c.lock(lock).unwrap();
            mount(&c, "lib.x", "x", "1");
            let before = (c.ls("").unwrap(), c.libs().unwrap(), c.locks().unwrap());
            for dry_run in [true, false] {
                let ds = c.upgrade("lib.x", &v2, "t", dry_run).unwrap_err();
                assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
                assert_eq!(
                    (c.ls("").unwrap(), c.libs().unwrap(), c.locks().unwrap()),
                    before
                );
            }
        }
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
            format!(
                "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps..]\nversion = \"1\"\nstate = \"{st}\"\n"
            ),
            format!(
                "name = \"x\"\nversion = \"1\"\nstate = \"{st}\"\n[deps..a]\nversion = \"1\"\nstate = \"{st}\"\n"
            ),
            format!("name = \"a\\nb\"\nversion = \"1\"\nstate = \"{st}\"\n"),
            format!("name = \"a\\tb\"\nversion = \"1\"\nstate = \"{st}\"\n"),
            format!("name = \"a\"b\"\nversion = \"1\"\nstate = \"{st}\"\n"),
        ] {
            let e = Manifest::parse(&bad).expect_err(&bad);
            assert_eq!(e.code, "lib.bad_bundle", "{bad:?}");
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

    /// A bundle holding `q.within`, which ends in a built-in's name: what migrate keeps in an
    /// image (`install_trusted`) when the library predates the built-in.
    fn shadowing_bundle() -> Bundle {
        let mut dev = Codebase::open_in_memory().unwrap();
        dev.define("(namespace k)\n(def one 1)").unwrap();
        let mut b = dev.pack("k", None, Some("1")).unwrap();
        b.sources.push(Source {
            kind: Kind::Term,
            name: "q.within".into(),
            source: "(def q.within 1)".into(),
        });
        b
    }

    #[test]
    fn packing_inside_a_kept_library_refuses_its_shadowed_names() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.install_trusted(&shadowing_bundle(), Some("lib.k"), "t")
            .unwrap();
        // The sub-namespace arm: `lib.k.q` lies in the mount and holds the name.
        let d = c
            .refuse_shadowed_library_names(Some("lib.k.q"), "pack again")
            .unwrap_err();
        assert_eq!(d.code, "resolve.reserved_name");
        assert!(
            d.message.contains("`lib.k` defines term `lib.k.q.within`")
                && d.message.contains("which would hide a built-in"),
            "{}",
            d.message
        );
        // `k` is not std, so the builtin bundle is no upgrade for it.
        let hint = d.hint.unwrap();
        assert!(
            hint.contains("a newer bundle of that library")
                && hint.contains("`alang lib upgrade --codebase <file> lib.k <bundle-dir>`")
                && !hint.contains("builtin")
                && hint.ends_with("then pack again"),
            "{hint}"
        );
        // The mount itself, and every library (export), refuse too.
        assert!(
            c.refuse_shadowed_library_names(Some("lib.k"), "pack again")
                .is_err()
        );
        assert!(c.refuse_shadowed_library_names(None, "export").is_err());
        // A namespace in the mount without such a name, or outside it, packs.
        c.refuse_shadowed_library_names(Some("lib.k.other"), "pack again")
            .unwrap();
        c.define("(namespace geo)\n(def two 2)").unwrap();
        c.refuse_shadowed_library_names(Some("geo"), "pack again")
            .unwrap();
    }

    #[test]
    fn a_kept_std_is_upgraded_from_the_builtin_bundle() {
        let mut c = Codebase::open_in_memory().unwrap();
        let mut b = shadowing_bundle();
        b.manifest.name = "std".into();
        c.install_trusted(&b, Some("lib.std"), "builtin").unwrap();
        let hint = c.unmount("lib.std").unwrap_err().hint.unwrap();
        assert!(
            hint.contains("`alang lib upgrade --codebase <file> lib.std builtin`")
                && !hint.contains("<bundle-dir>")
                && hint.ends_with("then unmount it"),
            "{hint}"
        );
    }

    #[test]
    fn a_shadowed_name_in_a_nested_dependency_says_to_upgrade_the_top_level_library() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace app)\n(def two 2)").unwrap();
        c.install_trusted(&shadowing_bundle(), Some("app.lib.dep"), "t")
            .unwrap();
        mount(&c, "app", "app", "1");
        let d = c.refuse_shadowed_library_names(None, "export").unwrap_err();
        assert!(
            d.message
                .contains("`app` defines term `app.lib.dep.q.within`"),
            "{}",
            d.message
        );
        let hint = d.hint.unwrap();
        assert!(
            hint.starts_with("`app.lib.dep` is a dependency of `app`")
                && hint.contains("upgrade the top-level library `app` first")
                && hint.contains("`alang lib upgrade --codebase <file> app <bundle-dir>`")
                && hint.ends_with("then export"),
            "{hint}"
        );
    }

    #[test]
    fn packing_a_namespace_refuses_a_dependency_with_shadowed_names() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace app)\n(def two 2)").unwrap();
        // The dependency arm: a mount under the packed namespace.
        c.install_trusted(&shadowing_bundle(), Some("app.lib.dep"), "t")
            .unwrap();
        let d = c
            .refuse_shadowed_library_names(Some("app"), "pack again")
            .unwrap_err();
        assert_eq!(d.code, "resolve.reserved_name");
        assert!(
            d.message
                .contains("`app.lib.dep` defines term `app.lib.dep.q.within`"),
            "{}",
            d.message
        );
        assert!(d.hint.unwrap().ends_with("then pack again"));
        c.define("(namespace other)\n(def three 3)").unwrap();
        c.refuse_shadowed_library_names(Some("other"), "pack again")
            .unwrap();
    }
}
