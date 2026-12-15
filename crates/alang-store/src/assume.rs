//! `(assume-total NAME)` (plan A11): a stored claim that a definition terminates. Its group is a
//! tag and the claimed member; it applies only while NAME is bound to that member.

use rusqlite::Connection;

use alang_syntax::{AssumeDecl, AstPath, Diagnostic};

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::codebase::{
    Codebase, Moved, TodoItem, Updated, merge_moves, recheck_dependents, recheck_groups,
};
use crate::db::{
    DbResult, Kind, MemberRef, MemberRow, clear_todo, get_name, group_dependencies, in_todo,
    insert_dep, insert_group, insert_member, internal, members_named, names, names_pointing_to,
    set_name, todos,
};
use crate::hash::Hash;
use crate::libs::refuse_read_only;
use crate::locks::{LockState, refuse_locked_drops};

pub(crate) const ASSUME_TAG: &[u8] = b"alang-assume-total\0";

/// An assumption, as `assumptions` lists it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Assumption {
    /// The definition it is about (and the assumption's own name).
    pub name: String,
    /// The member it was made for.
    pub at: MemberRef,
    /// `name` has moved since: the claim no longer applies.
    pub stale: bool,
    pub lock: Option<LockState>,
}

/// The stored group of an assumption about member `at`.
pub(crate) fn group_bytes(at: MemberRef) -> Vec<u8> {
    let mut b = ASSUME_TAG.to_vec();
    b.extend_from_slice(&at.hash.0);
    b.extend_from_slice(&at.idx.to_le_bytes());
    b
}

pub(crate) fn decode(bytes: &[u8]) -> DbResult<MemberRef> {
    let rest = bytes
        .strip_prefix(ASSUME_TAG)
        .filter(|r| r.len() == 36)
        .ok_or_else(|| internal("an assumption group is malformed"))?;
    Ok(MemberRef {
        hash: Hash(rest[..32].try_into().expect("32 bytes")),
        idx: u32::from_le_bytes(rest[32..].try_into().expect("4 bytes")),
    })
}

/// The member assumption `m` is about.
pub(crate) fn target(conn: &Connection, m: MemberRef) -> DbResult<MemberRef> {
    let (_, bytes) = crate::db::group(conn, &m.hash)?
        .ok_or_else(|| internal(format!("missing assumption group {}", m.hash)))?;
    decode(&bytes)
}

/// The names whose assumption currently applies: made for the member the name is bound to now,
/// and not in todo.
pub(crate) fn active(conn: &Connection) -> DbResult<Vec<String>> {
    let mut out = Vec::new();
    for (name, m) in names(conn, Kind::Assumption)? {
        if in_todo(conn, Kind::Assumption, &name)? {
            continue;
        }
        if get_name(conn, Kind::Term, &name)? == Some(target(conn, m)?) {
            out.push(name);
        }
    }
    Ok(out)
}

pub(crate) fn unknown(name: &str) -> Diagnostic {
    Diagnostic::new(
        "effect.assume_unknown",
        format!("`{name}` is not a current definition, so it cannot be assumed total"),
    )
    .at_path(&AstPath::root(name))
    .hint("define it first, or check the name (full names are needed outside its namespace)")
}

pub(crate) fn stale_reason(name: &str) -> String {
    format!(
        "effect.assumption_stale: `{name}` changed since it was assumed total; check it still terminates, then re-affirm with (assume-total {name})"
    )
}

/// Stores `(assume-total name)` for `name`'s current member, replacing any earlier one, then
/// re-checks `name`'s dependents (their `div` may go: plan A11). A locked assumption may be
/// re-affirmed; its lock drifts if the claim now names another member.
pub(crate) fn define_assumption(
    tx: &Connection,
    name: &str,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<MemberRef> {
    let (m, term) = store_assumption(tx, name)?;
    recheck_dependents(tx, &[term], moved, todo)?;
    recheck_stuck(tx, &[name.to_string()], moved, todo)?;
    Ok(m)
}

/// Re-checks the names in todo whose stored version reaches a version of one of the terms
/// `names`, directly or through other old versions, once an assumption about them is stored.
/// While the assumption was stale, a change to the term may have sent such a name to todo (its
/// row gained the `div` the claim had removed); it stayed bound to its old version, which uses
/// the term's old version, so re-checking the term's current dependents does not reach it. Each
/// one that checks now, with its type unchanged, leaves todo and its own dependents are
/// re-checked as an update's are; one that still fails stays in todo with the reason of this
/// re-check, except that one still naming something unbound keeps a `lib.*` reason it has
/// (such as `lib.removed`). A todo name that reaches none of them is not touched.
///
/// Callees are re-checked before their callers, so a caller stuck on a callee that has just been
/// re-checked sees the callee's new version. Names under a mount are left alone, as propagation
/// leaves them.
///
/// The versions of a term are the members first stored under its name (`members_named`). So a
/// version stored before the term was renamed is not one of them, and a todo name that reaches
/// only such a version is not re-checked; and an unrelated old term that once had the same name
/// counts as a version, so what reaches it is re-checked once more than needed (harmless: a
/// re-check of a name in todo either clears it or gives it a fresh reason).
pub(crate) fn recheck_stuck(
    tx: &Connection,
    names: &[String],
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    let mut stuck: HashMap<Hash, Vec<(Kind, String)>> = HashMap::new();
    for (kind, n, _) in todos(tx)? {
        if kind == Kind::Assumption {
            continue;
        }
        if let Some(m) = get_name(tx, kind, &n)? {
            stuck.entry(m.hash).or_default().push((kind, n));
        }
    }
    if stuck.is_empty() {
        return Ok(());
    }
    let mut versions: HashSet<MemberRef> = HashSet::new();
    for name in names {
        versions.extend(
            members_named(tx, name)?
                .into_iter()
                .filter(|(k, _)| *k == Kind::Term)
                .map(|(_, m)| m),
        );
    }
    // One walk of the graph of groups: whether each group reaches a version, and the stuck
    // groups that do, each after the stuck groups it reaches. A group's members are taken
    // together, so mutual recursion stays inside one node and the walk is over a DAG (a group's
    // hash covers what it refers to, so groups cannot refer to each other in a cycle).
    let mut reach: HashMap<Hash, bool> = HashMap::new();
    let mut order = Vec::new();
    for h in stuck.keys().copied().collect::<BTreeSet<_>>() {
        visit(tx, h, &versions, &stuck, &mut reach, &mut order)?;
    }
    let mut done: HashSet<Hash> = HashSet::new();
    for h in order {
        for (kind, n) in &stuck[&h] {
            // An earlier re-check may have moved it already.
            if !in_todo(tx, *kind, n)? {
                continue;
            }
            let Some(now) = get_name(tx, *kind, n)? else {
                continue;
            };
            if !done.insert(now.hash) {
                continue;
            }
            let group = names_pointing_to(tx, *kind, &now.hash)?;
            recheck_groups(tx, vec![(*kind, group)], moved, todo)?;
        }
    }
    Ok(())
}

/// Whether group `h` reaches a member of `versions` through its members' dependencies
/// (including one of its own members that is a version), memoized in `reach`; pushes each
/// stuck group that does onto `order`, after the stuck groups it reaches.
fn visit(
    tx: &Connection,
    h: Hash,
    versions: &HashSet<MemberRef>,
    stuck: &HashMap<Hash, Vec<(Kind, String)>>,
    reach: &mut HashMap<Hash, bool>,
    order: &mut Vec<Hash>,
) -> DbResult<bool> {
    if let Some(&r) = reach.get(&h) {
        return Ok(r);
    }
    // Only a guard: groups form a DAG, so no walk comes back to a group in progress.
    reach.insert(h, false);
    let mut hit = false;
    for d in group_dependencies(tx, &h)? {
        hit |= versions.contains(&d);
        if d.hash != h {
            hit |= visit(tx, d.hash, versions, stuck, reach, order)?;
        }
    }
    reach.insert(h, hit);
    if hit && stuck.contains_key(&h) {
        order.push(h);
    }
    Ok(hit)
}

/// `define_assumption` without the re-check: returns the assumption's member and the term's. A
/// batch stores all its assumptions first and then re-checks once, so that no dependent is
/// re-checked while a later assumption of the batch is still missing (it would move to a
/// member with `div`, and move back once that one is stored, leaving a claim made in between
/// stale).
pub(crate) fn store_assumption(tx: &Connection, name: &str) -> DbResult<(MemberRef, MemberRef)> {
    let Some(term) = get_name(tx, Kind::Term, name)? else {
        return Err(unknown(name));
    };
    let bytes = group_bytes(term);
    let m = MemberRef {
        hash: Hash::of(&bytes),
        idx: 0,
    };
    let source = AssumeDecl {
        name: name.to_string(),
    }
    .to_sexpr()
    .to_string();
    // Each insert ignores a row that is already there.
    insert_group(tx, Kind::Assumption, &m.hash, &bytes)?;
    insert_member(
        tx,
        m,
        &MemberRow {
            kind: Kind::Assumption,
            display_name: name.to_string(),
            source: source.clone(),
            first_order: false,
        },
    )?;
    insert_dep(tx, m, term)?;
    clear_todo(tx, Kind::Assumption, name)?;
    if get_name(tx, Kind::Assumption, name)? != Some(m) {
        set_name(tx, Kind::Assumption, name, Some((m, &source)), "define")?;
    }
    Ok((m, term))
}

impl Codebase {
    /// Every assumption, sorted by name, with whether it is stale and its lock state.
    pub fn assumptions(&self) -> Result<Vec<Assumption>, Diagnostic> {
        names(&self.conn, Kind::Assumption)?
            .into_iter()
            .map(|(name, m)| self.assumption_at(name, m))
            .collect()
    }

    /// The assumption about the definition `name`, if there is one (as `assumptions` gives it).
    pub fn assumption(&self, name: &str) -> Result<Option<Assumption>, Diagnostic> {
        match get_name(&self.conn, Kind::Assumption, name)? {
            Some(m) => Ok(Some(self.assumption_at(name.to_string(), m)?)),
            None => Ok(None),
        }
    }

    /// The assumption `name`, bound to member `m`.
    fn assumption_at(&self, name: String, m: MemberRef) -> Result<Assumption, Diagnostic> {
        let at = target(&self.conn, m)?;
        let stale = get_name(&self.conn, Kind::Term, &name)? != Some(at)
            || in_todo(&self.conn, Kind::Assumption, &name)?;
        let lock = self.lock_state(Kind::Assumption, &name)?;
        Ok(Assumption {
            name,
            at,
            stale,
            lock,
        })
    }

    /// `update` of `(assume-total name)`: re-affirms an existing assumption.
    pub(crate) fn reaffirm(&mut self, name: &str) -> Result<Updated, Vec<Diagnostic>> {
        let tx = self.conn.savepoint().map_err(|e| vec![internal(e)])?;
        if get_name(&tx, Kind::Assumption, name)
            .map_err(|d| vec![d])?
            .is_none()
        {
            return Err(vec![no_assumption(name).hint("use define to add it")]);
        }
        let (mut moved, mut todo) = (Vec::new(), Vec::new());
        define_assumption(&tx, name, &mut moved, &mut todo).map_err(|d| vec![d])?;
        tx.commit().map_err(|e| vec![internal(e)])?;
        Ok(Updated {
            moved: merge_moves(moved),
            todo,
            refines: Vec::new(),
            effects_inferred: Vec::new(),
            warnings: Vec::new(),
        })
    }

    /// Removes the assumption about `name`, then re-checks its dependents. Refused while it is
    /// locked (`spec.locked`), or under a mount (`lib.read_only`).
    pub fn unassume(&mut self, name: &str) -> Result<Updated, Vec<Diagnostic>> {
        let one = |d: Diagnostic| vec![d];
        refuse_read_only(&self.conn, name).map_err(one)?;
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let Some(m) = get_name(&tx, Kind::Assumption, name).map_err(one)? else {
            return Err(one(no_assumption(name).hint(
                "`assumptions` lists them; only (assume-total NAME) makes one",
            )));
        };
        refuse_locked_drops(&tx, Kind::Assumption, name, &[(name.to_string(), m)], &[])
            .map_err(one)?;
        // Users of the member it was made for may carry its claim (a rename does not re-check
        // them), and so may users of the member `name` is bound to now.
        let mut seeds = vec![target(&tx, m).map_err(one)?];
        if let Some(term) = get_name(&tx, Kind::Term, name).map_err(one)?
            && term != seeds[0]
        {
            seeds.push(term);
        }
        set_name(&tx, Kind::Assumption, name, None, "unassume").map_err(one)?;
        clear_todo(&tx, Kind::Assumption, name).map_err(one)?;
        // A via function may need the claim: without it, it can have `div` (A2).
        if let Some(d) = crate::via::revalidate_users(&tx, name).map_err(one)? {
            return Err(one(d));
        }
        let (mut moved, mut todo) = (Vec::new(), Vec::new());
        recheck_dependents(&tx, &seeds, &mut moved, &mut todo).map_err(one)?;
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(Updated {
            moved: merge_moves(moved),
            todo,
            refines: Vec::new(),
            effects_inferred: Vec::new(),
            warnings: Vec::new(),
        })
    }
}

fn no_assumption(name: &str) -> Diagnostic {
    Diagnostic::new("store.not_found", format!("`{name}` has no assumption"))
        .at_path(&AstPath::root(name))
}
