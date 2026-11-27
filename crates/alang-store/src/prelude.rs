//! The prelude's data group (spec §3.1): hashed like any data group, stored in every codebase,
//! and named here rather than in the `names` table, so it can't be renamed, updated or exported.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use alang_syntax::{Diagnostic, last_segment, namespace_of, qualify};
use alang_types::{Env, PRELUDE};
use rusqlite::Connection;

use crate::batch::NoExternal;
use crate::convert::Ctx;
use crate::db::{
    DbResult, Kind, MemberRef, MemberRow, insert_group, insert_member, internal, names,
};
use crate::effect::load_effect;
use crate::group::{HashedGroup, hash_data_group};
use crate::hash::Hash;
use crate::hir::HData;
use crate::view::load_data_group;

struct Prelude {
    group: HashedGroup<HData>,
    /// Type name → its member, with its source and first-order flag.
    members: Vec<(&'static str, MemberRef, &'static str, bool)>,
}

fn prelude() -> &'static Prelude {
    static P: OnceLock<Prelude> = OnceLock::new();
    P.get_or_init(|| {
        let env = Env::new();
        let local: Vec<String> = PRELUDE.iter().map(|(n, _)| n.to_string()).collect();
        let none = HashMap::new();
        // `ty_ref` never asks `prelude()` for a member while it is being built: every PRELUDE
        // name is in `data_local`, which it checks before `prelude_member`.
        let ctx = Ctx {
            data_local: &local,
            term_local: &[],
            data: &none,
            terms: &none,
            effects: &HashMap::new(),
            mentioned: &Default::default(),
            external: &NoExternal,
        };
        let infos: Vec<_> = PRELUDE
            .iter()
            .map(|(n, _)| env.data(n).expect("Env::new has the prelude"))
            .collect();
        let hdata = infos
            .iter()
            .map(|d| ctx.data(d).expect("the prelude converts"))
            .collect();
        let (group, idx) = hash_data_group(hdata);
        let members = PRELUDE
            .iter()
            .zip(&infos)
            .zip(idx)
            .map(|(((name, src), info), i)| {
                (
                    *name,
                    MemberRef {
                        hash: group.hash,
                        idx: i,
                    },
                    *src,
                    info.first_order,
                )
            })
            .collect();
        Prelude { group, members }
    })
}

/// The hash of the prelude's data group. This is the crate's only public prelude surface:
/// consumers load the group with `Codebase::data_group(&prelude_hash())`.
pub fn prelude_hash() -> Hash {
    prelude().group.hash
}

/// The member a prelude type name refers to.
pub(crate) fn prelude_member(name: &str) -> Option<MemberRef> {
    prelude()
        .members
        .iter()
        .find(|(n, ..)| *n == name)
        .map(|(_, m, ..)| *m)
}

/// The prelude's group hash in images made before V3 (`alang migrate` reads them).
const LEGACY_PRELUDE: &str = "41a50f2fdad7ce2739cfd01481ab593eee5f862717204472b1d32b6845d03126";

/// The legacy prelude's members, by index. The order is not the current one: members are
/// ordered by their encoding, which V3 changed.
const LEGACY_ORDER: [&str; 6] = ["Pair", "Result", "IoError", "Either", "Option", "FileInfo"];

fn legacy_prelude_hash() -> Hash {
    static H: OnceLock<Hash> = OnceLock::new();
    *H.get_or_init(|| Hash::from_hex(LEGACY_PRELUDE).expect("a valid hash"))
}

/// The prelude type name of a member: of the current prelude, or of the prelude in images made
/// before V3.
pub(crate) fn prelude_name(m: MemberRef) -> Option<&'static str> {
    if m.hash == legacy_prelude_hash() {
        return LEGACY_ORDER.get(m.idx as usize).copied();
    }
    prelude()
        .members
        .iter()
        .find(|(_, pm, ..)| *pm == m)
        .map(|(n, ..)| *n)
}

/// Every prelude member with its name.
pub(crate) fn prelude_members() -> impl Iterator<Item = (&'static str, MemberRef)> {
    prelude().members.iter().map(|(n, m, ..)| (*n, *m))
}

/// Whether the group and all its member rows are already stored (read-only probe).
fn installed(conn: &Connection) -> DbResult<bool> {
    let p = prelude();
    let hash = &p.group.hash.0[..];
    let group: i64 = conn
        .query_row("SELECT COUNT(*) FROM groups WHERE hash = ?1", [hash], |r| {
            r.get(0)
        })
        .map_err(internal)?;
    let members: i64 = conn
        .query_row(
            "SELECT COUNT(*) FROM members WHERE hash = ?1",
            [hash],
            |r| r.get(0),
        )
        .map_err(internal)?;
    Ok(group == 1 && members == p.members.len() as i64)
}

/// Makes sure the prelude is stored. An image that already has it is not written to (so
/// read-only and concurrently locked images open). Otherwise current names are checked for
/// clashes first, so a refused open leaves the image untouched, and then every row is written in
/// one transaction.
pub(crate) fn ensure(conn: &Connection) -> DbResult<()> {
    check_builtin_type_conflicts(conn)?;
    if installed(conn)? {
        return Ok(());
    }
    check_conflicts(conn)?;
    let tx = conn.unchecked_transaction().map_err(internal)?;
    install(&tx)?;
    tx.commit().map_err(internal)
}

/// Built-in types added after images may have been written (C2). A current data type with one of
/// these names would clash with it.
const LATE_BUILTIN_TYPES: &[&str] = &["Task", "Scope", "Chan", "Mutex", "Bytes"];

/// Built-in terms added by B1, after images may have been written. A current top-level term with
/// one of these names would clash with it, and a namespaced name ending in one (`geo.round`) is
/// reserved (`resolve::reserved`), so `alang migrate` refuses such an image up front (B1 spec
/// §11). A fixed list rather than `alang_types::BUILTINS`, which gains these names over B1's
/// tasks.
const LATE_BUILTIN_TERMS: &[&str] = &[
    "sqrt",
    "floor",
    "ceil",
    "round",
    "trunc",
    "exp",
    "log",
    "log2",
    "log10",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "powf",
    "atan2",
    "is-nan",
    "is-infinite",
    "is-finite",
    "string->float",
    "bit-and",
    "bit-or",
    "bit-xor",
    "bit-not",
    "bit-count",
    "shift-left",
    "shift-right",
    "shift-right-logical",
    "random-seed",
    "bytes-length",
    "bytes-get",
    "bytes-slice",
    "bytes-append",
    "string->bytes",
    "bytes->string",
    "bytes-from-array",
    "bytes-to-array",
    "read-file-bytes",
    "write-file-bytes",
];

/// The current names of `kind` that are in `list`, sorted. A name in `list` has one segment, so
/// only top-level names match.
fn current_names_in(conn: &Connection, kind: Kind, list: &[&str]) -> DbResult<Vec<String>> {
    let marks = vec!["?"; list.len()].join(", ");
    let sql = format!("SELECT name FROM names WHERE kind = ? AND name IN ({marks}) ORDER BY name");
    let mut stmt = conn.prepare(&sql).map_err(internal)?;
    stmt.query_map(
        rusqlite::params_from_iter(std::iter::once(kind.as_str()).chain(list.iter().copied())),
        |r| r.get::<_, String>(0),
    )
    .map_err(internal)?
    .map(|n| n.map_err(internal))
    .collect()
}

/// `store.prelude_conflict` for the clashes `found` (each already described, as ``term `x` ``),
/// which are now built-ins of the kind `noun` ("built-in type", "built-in").
fn prelude_conflict(found: &[String], noun: &str, hint: &str) -> Diagnostic {
    let (which, what) = if found.len() == 1 {
        ("is", format!("a {noun}"))
    } else {
        ("are", format!("{noun}s"))
    };
    Diagnostic::new(
        "store.prelude_conflict",
        format!(
            "this codebase's current names define {}, which {which} now {what}",
            found.join(", ")
        ),
    )
    .hint(hint)
}

/// Whether `name` is a library's (under a mount): migrate re-installs libraries from their
/// bundles, so their names are not the user's to rename.
fn in_library(mounts: &[String], name: &str) -> bool {
    mounts.iter().any(|m| crate::libs::under(m, name))
}

/// `resolve::reserved`'s rule for the late built-ins only: the namespaced name `full` ends in a
/// late built-in term or type name.
fn ends_in_late_builtin(full: &str) -> bool {
    !namespace_of(full).is_empty() && {
        let last = last_segment(full);
        LATE_BUILTIN_TERMS.contains(&last) || LATE_BUILTIN_TYPES.contains(&last)
    }
}

/// The current names that clash with anything built in since the image may have been written,
/// each described (``term `round` ``). At the top level: a data type named like a late built-in
/// type, or a term or an effect's operation named like a late built-in term. In a namespace, any
/// type, constructor, term, effect, operation or law whose last segment is a late built-in's
/// name, as `resolve::reserved` sees it. Names under a library's mount count only `with_libraries`.
pub(crate) fn late_builtin_clashes(
    conn: &Connection,
    with_libraries: bool,
) -> DbResult<Vec<String>> {
    let mounts: Vec<String> = crate::libs::all_libs(conn)?
        .into_iter()
        .map(|l| l.mount)
        .collect();
    let mut found: Vec<String> = Vec::new();
    for (kind, what) in [
        (Kind::Data, "type"),
        (Kind::Term, "term"),
        (Kind::Effect, "effect"),
        (Kind::Law, "law"),
    ] {
        for (name, m) in names(conn, kind)? {
            if !with_libraries && in_library(&mounts, &name) {
                continue;
            }
            let top_level_clash = namespace_of(&name).is_empty()
                && match kind {
                    Kind::Data => LATE_BUILTIN_TYPES.contains(&name.as_str()),
                    Kind::Term => LATE_BUILTIN_TERMS.contains(&name.as_str()),
                    _ => false,
                };
            if top_level_clash || ends_in_late_builtin(&name) {
                found.push(format!("{what} `{name}`"));
            }
            // Constructors and operations are named in their type's or effect's namespace.
            let ns = namespace_of(&name);
            let parts: Vec<String> = match kind {
                Kind::Data => load_data_group(conn, m.hash)?
                    .get(m.idx as usize)
                    .map(|d| d.ctors.iter().map(|c| c.name.clone()).collect())
                    .unwrap_or_default(),
                Kind::Effect => load_effect(conn, m.hash)?
                    .ops
                    .into_iter()
                    .map(|o| o.name)
                    .collect(),
                _ => Vec::new(),
            };
            let part = if kind == Kind::Data {
                "constructor"
            } else {
                "operation"
            };
            for p in parts {
                let full = qualify(ns, &p);
                let clash = if ns.is_empty() {
                    kind == Kind::Effect && LATE_BUILTIN_TERMS.contains(&full.as_str())
                } else {
                    ends_in_late_builtin(&full)
                };
                if clash {
                    found.push(format!("{part} `{full}` of `{name}`"));
                }
            }
        }
    }
    Ok(found)
}

/// `Err` when the image's current names, outside libraries, clash with anything built in since
/// it may have been written (`late_builtin_clashes`). The import would refuse them, so `alang
/// migrate` refuses such an image before writing anything (B1 spec §11). Library names are left
/// out: migrate re-installs libraries from their bundles, and the bundles' authors rename them.
/// Reads only.
pub(crate) fn refuse_late_builtins(conn: &Connection) -> DbResult<()> {
    let found = late_builtin_clashes(conn, false)?;
    if found.is_empty() {
        return Ok(());
    }
    Err(prelude_conflict(
        &found,
        "built-in",
        "rename them with the alang that wrote this image (e.g. rename round to my-round), then \
         migrate again",
    ))
}

/// `Err` when a current data type has the name of a late built-in type. Cheap (one query), so
/// it runs on every open.
fn check_builtin_type_conflicts(conn: &Connection) -> DbResult<()> {
    let found: Vec<String> = current_names_in(conn, Kind::Data, LATE_BUILTIN_TYPES)?
        .into_iter()
        .map(|n| format!("type `{n}`"))
        .collect();
    if found.is_empty() {
        return Ok(());
    }
    Err(prelude_conflict(
        &found,
        "built-in type",
        "export it with the alang version that wrote it, rename these current names in the text \
         tree, and import the tree into a new codebase",
    ))
}

fn install(conn: &Connection) -> DbResult<()> {
    let p = prelude();
    insert_group(conn, Kind::Data, &p.group.hash, &p.group.bytes)?;
    for (name, m, src, first_order) in &p.members {
        insert_member(
            conn,
            *m,
            &MemberRow {
                kind: Kind::Data,
                display_name: name.to_string(),
                source: src.to_string(),
                first_order: *first_order,
            },
        )?;
    }
    Ok(())
}

/// `Err` when a current name is a prelude type, or a current type has a prelude constructor's
/// name (an image written before the prelude existed). Only run when the prelude is first
/// installed, so its cost is paid once per image.
///
/// It compares stored `HCtor.name`s, which are relative to their type's namespace for types
/// hashed after namespaces existed: a constructor `geo.Nil` of `geo.T` is stored as `Nil`.
pub(crate) fn check_conflicts(conn: &Connection) -> DbResult<()> {
    let p = prelude();
    let ctor_names: HashSet<&str> = p
        .group
        .members
        .iter()
        .flat_map(|d| d.ctors.iter().map(|c| c.name.as_str()))
        .collect();
    let mut found = Vec::new();
    let current = names(conn, Kind::Data)?;
    for (name, _) in &current {
        if prelude_member(name).is_some() {
            found.push(format!("type `{name}`"));
        }
    }
    let mut groups: HashMap<Hash, Vec<HData>> = HashMap::new();
    for (name, m) in &current {
        if let Entry::Vacant(e) = groups.entry(m.hash) {
            e.insert(load_data_group(conn, m.hash)?);
        }
        if let Some(d) = groups[&m.hash].get(m.idx as usize) {
            for c in &d.ctors {
                if ctor_names.contains(c.name.as_str()) {
                    found.push(format!("constructor `{}` of `{name}`", c.name));
                }
            }
        }
    }
    if found.is_empty() {
        return Ok(());
    }
    Err(Diagnostic::new(
        "store.prelude_conflict",
        format!(
            "this codebase's current names define {}, which the prelude now provides",
            found.join(", ")
        ),
    )
    .hint(
        "export it with the alang version that wrote it, rename these current names in the text \
         tree, and import the tree into a new codebase",
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_legacy_prelude_names_every_prelude_type() {
        let mut names: Vec<&str> = (0..LEGACY_ORDER.len() as u32)
            .map(|idx| {
                prelude_name(MemberRef {
                    hash: legacy_prelude_hash(),
                    idx,
                })
                .unwrap()
            })
            .collect();
        names.sort();
        let mut current: Vec<&str> = prelude_members().map(|(n, _)| n).collect();
        current.sort();
        assert_eq!(names, current);
        let past = MemberRef {
            hash: legacy_prelude_hash(),
            idx: LEGACY_ORDER.len() as u32,
        };
        assert_eq!(prelude_name(past), None);
    }
}
