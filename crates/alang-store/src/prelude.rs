//! The prelude's data group (spec §3.1): hashed like any data group, stored in every codebase,
//! and named here rather than in the `names` table, so it can't be renamed, updated or exported.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use alang_syntax::Diagnostic;
use alang_types::{Env, PRELUDE};
use rusqlite::Connection;

use crate::batch::NoExternal;
use crate::convert::Ctx;
use crate::db::{DbResult, Kind, MemberRef, MemberRow, insert_group, insert_member, names};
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
        // Prelude types don't mention each other, so `ty_ref` never asks for the prelude
        // while it is being built.
        let ctx = Ctx {
            data_local: &local,
            term_local: &[],
            data: &none,
            terms: &none,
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

/// The hash of the prelude's data group.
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

/// The prelude type name of a member.
pub(crate) fn prelude_name(m: MemberRef) -> Option<&'static str> {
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

/// Stores the prelude's group and member rows; a no-op when they are already there.
pub(crate) fn install(conn: &Connection) -> DbResult<()> {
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
/// name (an image written before the prelude existed).
pub(crate) fn check_conflicts(conn: &Connection) -> DbResult<()> {
    let p = prelude();
    let ctor_names: HashSet<&str> = p
        .group
        .members
        .iter()
        .flat_map(|d| d.ctors.iter().map(|c| c.name.as_str()))
        .collect();
    let mut found = Vec::new();
    for (name, m) in names(conn, Kind::Data)? {
        if prelude_member(&name).is_some() {
            found.push(format!("type `{name}`"));
        }
        let group = load_data_group(conn, m.hash)?;
        if let Some(d) = group.get(m.idx as usize) {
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
            "this codebase defines {}, which the prelude now provides",
            found.join(", ")
        ),
    )
    .hint(
        "export it with the alang version that wrote it, rename these in the text tree, and \
         import the tree into a new codebase",
    ))
}
