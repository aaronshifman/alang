//! The prelude's data group (spec §3.1): hashed like any data group, stored in every codebase,
//! and named here rather than in the `names` table, so it can't be renamed, updated or exported.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use alang_syntax::Diagnostic;
use alang_types::{Env, PRELUDE};
use rusqlite::Connection;

use crate::batch::NoExternal;
use crate::convert::Ctx;
use crate::db::{
    DbResult, Kind, MemberRef, MemberRow, insert_group, insert_member, internal, names,
};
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

/// Built-in terms added by B1, after images may have been written. A current top-level term
/// with one of these names would clash with it, so `alang migrate` refuses such an image up front
/// (B1 spec §11); a namespaced name (`geo.round`) never equals one. A fixed list rather than
/// `alang_types::BUILTINS`, which gains these names over B1's tasks.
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
    "pow",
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

/// The current term names that are late built-in terms, sorted.
pub(crate) fn late_builtin_term_conflicts(conn: &Connection) -> DbResult<Vec<String>> {
    let marks = vec!["?"; LATE_BUILTIN_TERMS.len()].join(", ");
    let sql = format!("SELECT name FROM names WHERE kind = ? AND name IN ({marks}) ORDER BY name");
    let kind = Kind::Term.as_str();
    let mut stmt = conn.prepare(&sql).map_err(internal)?;
    stmt.query_map(
        rusqlite::params_from_iter(std::iter::once(kind).chain(LATE_BUILTIN_TERMS.iter().copied())),
        |r| r.get::<_, String>(0),
    )
    .map_err(internal)?
    .map(|n| n.map_err(internal))
    .collect()
}

/// `Err` when a current data type has the name of a late built-in type. Cheap (one query), so
/// it runs on every open.
fn check_builtin_type_conflicts(conn: &Connection) -> DbResult<()> {
    let marks = vec!["?"; LATE_BUILTIN_TYPES.len()].join(", ");
    let sql = format!("SELECT name FROM names WHERE kind = ? AND name IN ({marks}) ORDER BY name");
    let kind = Kind::Data.as_str();
    let mut stmt = conn.prepare(&sql).map_err(internal)?;
    let found: Vec<String> = stmt
        .query_map(
            rusqlite::params_from_iter(
                std::iter::once(kind).chain(LATE_BUILTIN_TYPES.iter().copied()),
            ),
            |r| r.get::<_, String>(0),
        )
        .map_err(internal)?
        .map(|n| n.map(|n| format!("type `{n}`")).map_err(internal))
        .collect::<DbResult<_>>()?;
    if found.is_empty() {
        return Ok(());
    }
    let (which, types) = if found.len() == 1 {
        ("is", "a built-in type")
    } else {
        ("are", "built-in types")
    };
    Err(Diagnostic::new(
        "store.prelude_conflict",
        format!(
            "this codebase's current names define {}, which {which} now {types}",
            found.join(", ")
        ),
    )
    .hint(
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
