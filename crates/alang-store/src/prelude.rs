//! The prelude's data group (spec §3.1): hashed like any data group, stored in every codebase,
//! and named here rather than in the `names` table, so it can't be renamed, updated or exported.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use alang_syntax::{Diagnostic, last_segment, namespace_of};
use alang_types::{Env, PRELUDE, PRELUDE_NET, PRELUDE_TLS};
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
use crate::view::{ctor_namer, load_data_group};

struct Prelude {
    /// The prelude's data groups: PRELUDE's, then PRELUDE_NET's (N4 plan A4), then PRELUDE_TLS's
    /// (N6 plan A8).
    groups: Vec<HashedGroup<HData>>,
    /// Type name → its member, with its source and first-order flag, over every group.
    members: Vec<(&'static str, MemberRef, &'static str, bool)>,
}

fn prelude() -> &'static Prelude {
    static P: OnceLock<Prelude> = OnceLock::new();
    P.get_or_init(|| {
        let env = Env::new();
        let mut groups = Vec::new();
        let mut members = Vec::new();
        // The members built so far, by name: a later group may mention an earlier one's types
        // (PRELUDE_TLS mentions NetError).
        let mut built: HashMap<String, (Hash, u32)> = HashMap::new();
        for table in [PRELUDE, PRELUDE_NET, PRELUDE_TLS] {
            let local: Vec<String> = table.iter().map(|(n, _)| n.to_string()).collect();
            let none = HashMap::new();
            // `ty_ref` never asks `prelude()` for a member while it is being built: every name
            // a table's types mention is built in, in its `data_local` or in `built` (all three
            // checked before `prelude_member`).
            let ctx = Ctx {
                data_local: &local,
                term_local: &[],
                data: &built,
                terms: &none,
                effects: &HashMap::new(),
                mentioned: &Default::default(),
                external: &NoExternal,
            };
            let infos: Vec<_> = table
                .iter()
                .map(|(n, _)| env.data(n).expect("Env::new has the prelude"))
                .collect();
            let hdata = infos
                .iter()
                .map(|d| ctx.data(d).expect("the prelude converts"))
                .collect();
            let (group, idx) = hash_data_group(hdata);
            members.extend(
                table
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
                    }),
            );
            for (name, m, ..) in &members {
                built.insert(name.to_string(), (m.hash, m.idx));
            }
            groups.push(group);
        }
        Prelude { groups, members }
    })
}

/// The hash of the prelude's main data group (PRELUDE's types). Consumers load the group with
/// `Codebase::data_group(&prelude_hash())`.
pub fn prelude_hash() -> Hash {
    prelude().groups[0].hash
}

/// The hash of the prelude's net group (PRELUDE_NET: NetError), hashed apart from the main group
/// so that adding it moved no existing hash (N4 plan A4).
pub fn net_prelude_hash() -> Hash {
    prelude().groups[1].hash
}

/// The hash of the prelude's tls group (PRELUDE_TLS: TlsError), hashed apart from the other
/// groups so that adding it moved no existing hash (N6 plan A8).
pub fn tls_prelude_hash() -> Hash {
    prelude().groups[2].hash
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

/// Whether every prelude group and all its member rows are already stored (read-only probe).
fn installed(conn: &Connection) -> DbResult<bool> {
    let p = prelude();
    for g in &p.groups {
        let hash = &g.hash.0[..];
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
        if group != 1 || members != g.members.len() as i64 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Makes sure the prelude (every group) is stored. An image that already has it is not written
/// to (so read-only and concurrently locked images open). Otherwise current names are checked
/// for clashes first, so a refused open leaves the image untouched, and then every row is
/// written in one transaction. An image made before N4 lacks the net group, and one made before
/// N6 the tls group, but `init` refuses both (format 4 or older, `store.needs_rewrite`; format 5
/// or 6, `store.needs_migration`) before this runs.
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

/// Built-in types added after images may have been written (C2, B1, N4, N6), and the prelude
/// types N4 and N6 added (`NetError`, `TlsError`). A current data type with one of these names
/// would clash with it.
const LATE_BUILTIN_TYPES: &[&str] = &[
    "Task", "Scope", "Chan", "Mutex", "Bytes", "Conn", "Listener", "NetError", "TlsConn",
    "TlsError",
];

/// The constructors of N4's prelude type NetError (`PRELUDE_NET`) and N6's TlsError
/// (`PRELUDE_TLS`). Constructor names are global, so a current top-level constructor with one of
/// these names clashes, and a namespaced name ending in one is reserved (`resolve::reserved`
/// reserves prelude constructor names).
const LATE_PRELUDE_CTORS: &[&str] = &[
    "Refused",
    "Reset",
    "Unreachable",
    "HostNotFound",
    "AddrInUse",
    "NotAllowed",
    "Closed",
    "Busy",
    "NetOther",
    "TlsNet",
    "BadCert",
    "NameMismatch",
    "Expired",
    "UntrustedRoot",
    "Handshake",
];

/// Built-in terms added by B1, N4, N6 and N7a, after images may have been written. A current
/// top-level term with one of these names would clash with it, and a namespaced name ending in
/// one (`geo.round`) is reserved (`resolve::reserved`), so `alang migrate` refuses such an image
/// up front (B1 spec §11). A fixed list rather than `alang_types::BUILTINS`, which gained these
/// names over B1's, N4's, N6's and N7a's tasks.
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
    "net-resolve",
    "tcp-connect",
    "tcp-listen",
    "tcp-accept",
    "tcp-read",
    "tcp-write",
    "tcp-shutdown",
    "tcp-close",
    "listener-close",
    "conn-addrs",
    "listener-addr",
    "tls-connect",
    "tls-read",
    "tls-write",
    "tls-close",
    "tls-info",
    "catch-fault",
    "within",
    "real-path",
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

/// `resolve::reserved`'s rule for the late built-ins only: the late built-in term, type or
/// prelude constructor name that the namespaced name `full` ends in.
fn late_builtin_ending(full: &str) -> Option<&str> {
    let last = last_segment(full);
    (!namespace_of(full).is_empty()
        && (LATE_BUILTIN_TERMS.contains(&last)
            || LATE_BUILTIN_TYPES.contains(&last)
            || LATE_PRELUDE_CTORS.contains(&last)))
    .then_some(last)
}

/// Whether the late name `n` is one of N4's or N6's prelude names (a `PRELUDE_NET` or
/// `PRELUDE_TLS` type, or one of their constructors) rather than a built-in.
fn is_late_prelude_name(n: &str) -> bool {
    LATE_PRELUDE_CTORS.contains(&n) || PRELUDE_NET.iter().chain(PRELUDE_TLS).any(|(t, _)| *t == n)
}

/// A current name that clashes with a late built-in.
struct Clash {
    /// What it is, e.g. ``term `geo.round` (ends in `round`)``.
    what: String,
    /// It is namespaced, so it ends in a built-in name rather than being one.
    namespaced: bool,
    /// The name it is or ends in is a prelude name (NetError, TlsError or one of their
    /// constructors), not a built-in.
    prelude: bool,
}

/// The current names that clash with anything built in since the image may have been written.
/// At the top level: a data type or effect named like a late built-in type, a term or an
/// effect's operation named like a late built-in term, or a constructor named like a late
/// prelude constructor. In a namespace, any type, constructor, term, effect, operation or law
/// whose last segment is a late built-in's name, as `resolve::reserved` sees it.
///
/// Names under a library's mount are exempt: they are its author's, and the image's owner can
/// only upgrade or remove it, not rename them. Migrate re-installs the image's own bundle without
/// `resolve::reserved` (`install_trusted`), so the library keeps its name (std 0.8.0's
/// `queue.internal.within`, from before `within` was built in), and code in its namespace keeps
/// reaching its own definition, as it did when written. A name under `lib.` that no mount holds
/// (one `lib unmount --keep` left, say) is the user's, and is checked.
fn clashes(conn: &Connection) -> DbResult<Vec<Clash>> {
    let mounts: Vec<String> = crate::libs::all_libs(conn)?
        .into_iter()
        .map(|l| l.mount)
        .collect();
    let mut found = Vec::new();
    // Every kind that binds a new name (as `resolve::reserved` sees it): a new named kind must be
    // added here, or migrate lets its clashes through to fail late in the import.
    for (kind, what) in [
        (Kind::Data, "type"),
        (Kind::Term, "term"),
        (Kind::Effect, "effect"),
        (Kind::Law, "law"),
    ] {
        for (name, m) in names(conn, kind)? {
            if mounts.iter().any(|mount| crate::libs::under(mount, &name)) {
                continue;
            }
            // `hit`: the late name it is or ends in.
            let mut push = |what: String, namespaced: bool, hit: &str| {
                found.push(Clash {
                    what,
                    namespaced,
                    prelude: is_late_prelude_name(hit),
                })
            };
            // `alang migrate` reaches the `Kind::Data` case: `open_legacy` doesn't run `ensure`,
            // whose `check_builtin_type_conflicts` refuses such a type on a normal open.
            let top_level = namespace_of(&name).is_empty()
                && match kind {
                    Kind::Data | Kind::Effect => LATE_BUILTIN_TYPES.contains(&name.as_str()),
                    Kind::Term => LATE_BUILTIN_TERMS.contains(&name.as_str()),
                    _ => false,
                };
            if top_level {
                push(format!("{what} `{name}`"), false, &name);
            } else if let Some(last) = late_builtin_ending(&name) {
                push(format!("{what} `{name}` (ends in `{last}`)"), true, last);
            }
            let Some((part, parts)) = parts_of(conn, kind, m)? else {
                continue;
            };
            // Constructors and operations are named in their type's or effect's namespace.
            let full_name = ctor_namer(&name);
            for p in parts {
                let full = full_name(&p);
                if namespace_of(&full).is_empty() {
                    let late = match kind {
                        Kind::Effect => LATE_BUILTIN_TERMS,
                        _ => LATE_PRELUDE_CTORS,
                    };
                    if late.contains(&full.as_str()) {
                        push(format!("{part} `{full}` of `{name}`"), false, &full);
                    }
                } else if let Some(last) = late_builtin_ending(&full) {
                    push(
                        format!("{part} `{full}` of `{name}` (ends in `{last}`)"),
                        true,
                        last,
                    );
                }
            }
        }
    }
    Ok(found)
}

/// The constructors of the data type, or the operations of the effect, `m` (unqualified), with
/// what to call one; `None` for another kind.
fn parts_of(
    conn: &Connection,
    kind: Kind,
    m: MemberRef,
) -> DbResult<Option<(&'static str, Vec<String>)>> {
    Ok(match kind {
        Kind::Data => Some((
            "constructor",
            load_data_group(conn, m.hash)?
                .get(m.idx as usize)
                .map(|d| d.ctors.iter().map(|c| c.name.clone()).collect())
                .unwrap_or_default(),
        )),
        Kind::Effect => Some((
            "operation",
            load_effect(conn, m.hash)?
                .ops
                .into_iter()
                .map(|o| o.name)
                .collect(),
        )),
        _ => None,
    })
}

/// The current names under `mount` that `resolve::reserved` refuses (types, constructors, terms,
/// effects, operations and laws ending in a built-in's name), described (``term `x.within` ``).
/// A library migrate kept may hold some (`install_trusted`); `lib unmount --keep` refuses to make
/// them the user's.
pub(crate) fn reserved_under(conn: &Connection, mount: &str) -> DbResult<Vec<String>> {
    let mut found = Vec::new();
    for (kind, what) in [
        (Kind::Data, "type"),
        (Kind::Term, "term"),
        (Kind::Effect, "effect"),
        (Kind::Law, "law"),
    ] {
        for (name, m) in names(conn, kind)? {
            if !crate::libs::under(mount, &name) {
                continue;
            }
            if crate::resolve::reserved(&name, what).is_err() {
                found.push(format!("{what} `{name}`"));
            }
            let Some((part, parts)) = parts_of(conn, kind, m)? else {
                continue;
            };
            let full_name = ctor_namer(&name);
            for p in parts {
                let full = full_name(&p);
                if crate::resolve::reserved(&full, part).is_err() {
                    found.push(format!("{part} `{full}` of `{name}`"));
                }
            }
        }
    }
    Ok(found)
}

/// Every current name outside a library's mount that clashes with a late built-in (`clashes`),
/// described.
pub(crate) fn late_builtin_clashes(conn: &Connection) -> DbResult<Vec<String>> {
    Ok(clashes(conn)?.into_iter().map(|c| c.what).collect())
}

/// `Err` when the image's current names outside a library's mount clash with anything built in
/// since it may have been written (`clashes`). The import would refuse them, so `alang migrate`
/// refuses such an image before writing anything (B1 spec §11). Reads only.
pub(crate) fn refuse_late_builtins(conn: &Connection) -> DbResult<()> {
    let found = clashes(conn)?;
    if found.is_empty() {
        return Ok(());
    }
    let one = found.len() == 1;
    // What the clashing names now are: built-ins, prelude names (NetError's, TlsError's), or
    // both.
    let (a, many, name) = match (
        found.iter().any(|c| !c.prelude),
        found.iter().any(|c| c.prelude),
    ) {
        (true, false) => ("a built-in", "built-ins", "a built-in name"),
        (false, _) => ("a prelude name", "prelude names", "a prelude name"),
        (true, true) => (
            "a built-in or prelude name",
            "built-in or prelude names",
            "a built-in or prelude name",
        ),
    };
    let tail = match (
        found.iter().any(|c| !c.namespaced),
        found.iter().any(|c| c.namespaced),
    ) {
        (true, false) if one => format!("is now {a}"),
        (true, false) => format!("are now {many}"),
        (false, _) if one => format!("ends in {name}"),
        (false, _) => format!("end in {name}"),
        (true, true) => format!("are now {many}, or end in one"),
    };
    let described: Vec<String> = found.into_iter().map(|c| c.what).collect();
    Err(Diagnostic::new(
        "store.prelude_conflict",
        format!(
            "this codebase's current names define {}, which {tail}",
            described.join(", ")
        ),
    )
    .hint(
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
    for g in &p.groups {
        insert_group(conn, Kind::Data, &g.hash, &g.bytes)?;
    }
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
/// installed, so its cost is paid once per image. An image made before N4 or N6 never gets here:
/// it needs a rewrite or a migration (`init`), and migrate's `refuse_late_builtins` covers
/// NetError's and TlsError's names.
///
/// It compares stored `HCtor.name`s, which are relative to their type's namespace for types
/// hashed after namespaces existed: a constructor `geo.Nil` of `geo.T` is stored as `Nil`.
pub(crate) fn check_conflicts(conn: &Connection) -> DbResult<()> {
    let p = prelude();
    let ctor_names: HashSet<&str> = p
        .groups
        .iter()
        .flat_map(|g| &g.members)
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

    /// The late lists name real built-ins: every late term is in `BUILTINS`, every late type in
    /// `BUILTIN_TYPES` (or is NetError or TlsError, of `PRELUDE_NET` or `PRELUDE_TLS`), and the
    /// late prelude constructors are exactly NetError's and TlsError's, so the migrate refusal
    /// never names something that isn't one.
    #[test]
    fn late_builtin_names_are_builtins() {
        for n in LATE_BUILTIN_TERMS {
            assert!(
                alang_types::BUILTINS.iter().any(|(b, _)| b == n),
                "`{n}` is in LATE_BUILTIN_TERMS but not a built-in"
            );
        }
        // And the other way for N4 and N6: a built-in whose signature mentions an N4 or N6 type
        // is listed.
        for (b, sig) in alang_types::BUILTINS {
            let late = sig
                .split(|c: char| !(c.is_alphanumeric() || c == '-'))
                .any(|w| matches!(w, "Conn" | "Listener" | "NetError" | "TlsConn" | "TlsError"));
            assert!(
                !late || LATE_BUILTIN_TERMS.contains(b),
                "`{b}` uses an N4 or N6 type but is not in LATE_BUILTIN_TERMS"
            );
        }
        let late_prelude: Vec<&str> = PRELUDE_NET
            .iter()
            .chain(PRELUDE_TLS)
            .map(|(n, _)| *n)
            .collect();
        for n in LATE_BUILTIN_TYPES {
            assert!(
                alang_types::BUILTIN_TYPES.iter().any(|(b, _)| b == n) || late_prelude.contains(n),
                "`{n}` is in LATE_BUILTIN_TYPES but not a built-in type"
            );
        }
        for n in &late_prelude {
            assert!(
                LATE_BUILTIN_TYPES.contains(n),
                "`{n}` is a late prelude type but not in LATE_BUILTIN_TYPES"
            );
        }
        let env = Env::new();
        for n in LATE_PRELUDE_CTORS {
            let c = env
                .ctor(n)
                .unwrap_or_else(|| panic!("`{n}` is in LATE_PRELUDE_CTORS but not a constructor"));
            assert!(
                late_prelude.contains(&c.type_name.as_str()),
                "`{n}` is not a constructor of {late_prelude:?}"
            );
        }
        let mut all: Vec<&str> = late_prelude
            .iter()
            .flat_map(|t| env.data(t).unwrap().ctors.iter())
            .map(|c| c.name.as_str())
            .collect();
        all.sort();
        let mut late: Vec<&str> = LATE_PRELUDE_CTORS.to_vec();
        late.sort();
        assert_eq!(
            late, all,
            "LATE_PRELUDE_CTORS lists every NetError and TlsError constructor"
        );
    }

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
        let mut current: Vec<&str> = prelude_members()
            .filter(|(_, m)| m.hash == prelude_hash())
            .map(|(n, _)| n)
            .collect();
        current.sort();
        assert_eq!(names, current);
        let past = MemberRef {
            hash: legacy_prelude_hash(),
            idx: LEGACY_ORDER.len() as u32,
        };
        assert_eq!(prelude_name(past), None);
    }
}
