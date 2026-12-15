//! `context` (W1a §2): what surrounds one name, without any source.

use alang_syntax::Diagnostic;
use rusqlite::params;

use crate::assume::Assumption;
use crate::codebase::{Codebase, Item};
use crate::db::{Kind, MemberRef, dependencies, get_name, group, internal, member_at};
use crate::locks::LockState;
use crate::props::{LAW_TAG, REFINES_TAG};
use crate::view::{load_view, unnamed};

/// A member that refers to the name directly, as `dependents` lists it, without its type: one
/// entry per current name bound to it, or one under its `Name#hash` display when it has none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependent {
    pub kind: Kind,
    /// A current name, or `Name#hash`.
    pub name: String,
    pub at: MemberRef,
    /// The stored todo reason of that current name.
    pub todo: Option<String>,
}

/// What `context` shows about a name (W1a §2). Lists are whole; the MCP reply caps them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NameContext {
    /// Its item, as `view` gives it: kind, name (a current one, else `Name#hash`), hash,
    /// index, and type (a term's with its effect row).
    pub item: Item,
    /// `item.name` is the current name of this member, not an old or unnamed one's display.
    pub current: bool,
    /// Its stored todo reason (a current name only).
    pub todo: Option<String>,
    /// The members it refers to directly, as `dependencies` lists them.
    pub dependencies: Vec<Item>,
    /// The members that refer to it directly, sorted by name as `dependents` lists them. Built
    /// from one query, without types, so a name with hundreds of dependents stays cheap.
    pub dependents: Vec<Dependent>,
    /// How many notes the current name has, and how many of them are stale.
    pub notes: u32,
    pub stale_notes: u32,
    /// How many typed holes it holds (TH1).
    pub holes: u32,
    /// A current term's spec rows (requires rows included), by name, each with its lock.
    pub spec_rows: Vec<(String, Option<LockState>)>,
    /// The hand-written laws and the `(refines …)` laws that refer to it directly, by name.
    pub laws: Vec<String>,
    pub refines: Vec<String>,
    /// A current term's `(assume-total NAME)` claim.
    pub assumption: Option<Assumption>,
    /// A current spec row's, law's or claim's own lock.
    pub lock: Option<LockState>,
}

impl Codebase {
    /// What surrounds `name` (W1a §2): a current name or a hash prefix as `view` takes them.
    pub fn name_context(&self, name: &str) -> Result<NameContext, Diagnostic> {
        let env = load_view(&self.conn, &[])?;
        let v = self.view_in(&env, name)?;
        let item = v.item;
        let m = MemberRef {
            hash: item.hash,
            idx: item.idx,
        };
        let current = get_name(&self.conn, item.kind, &item.name)? == Some(m);
        let dependencies = self.items_sorted(&env, dependencies(&self.conn, m)?)?;
        let dependents = self.dependents_of(m)?;
        let (mut laws, mut refines) = (Vec::new(), Vec::new());
        for d in dependents.iter().filter(|d| d.kind == Kind::Law) {
            match group(&self.conn, &d.at.hash)? {
                Some((_, b)) if b.starts_with(REFINES_TAG) => refines.push(d.name.clone()),
                Some((_, b)) if b.starts_with(LAW_TAG) => laws.push(d.name.clone()),
                // An effect's law rows and conformance rows are listed as dependents only.
                _ => {}
            }
        }
        let mut spec_rows = Vec::new();
        let mut assumption = None;
        if current && item.kind == Kind::Term {
            let (mut rows, props) = self.spec_rows(&item.name)?;
            rows.extend(props);
            rows.sort_by(|a, b| a.name.cmp(&b.name));
            for p in rows {
                let lock = self.lock_state(Kind::Spec, &p.name)?;
                spec_rows.push((p.name, lock));
            }
            assumption = self
                .assumptions()?
                .into_iter()
                .find(|a| a.name == item.name);
        }
        let lock = if current && item.kind.is_lockable() {
            self.lock_state(item.kind, &item.name)?
        } else {
            None
        };
        let todo = if current {
            self.conn
                .query_row(
                    "SELECT reason FROM todo WHERE kind = ?1 AND name = ?2",
                    params![item.kind.as_str(), item.name],
                    |r| r.get::<_, String>(0),
                )
                .map(Some)
                .or_else(|e| match e {
                    rusqlite::Error::QueryReturnedNoRows => Ok(None),
                    e => Err(internal(e)),
                })?
        } else {
            None
        };
        Ok(NameContext {
            todo,
            dependencies,
            dependents,
            notes: v.notes.map_or(0, |s| s.count),
            stale_notes: v.notes.map_or(0, |s| s.stale),
            holes: u32::try_from(v.holes.len()).unwrap_or(u32::MAX),
            spec_rows,
            laws,
            refines,
            assumption,
            lock,
            current,
            item,
        })
    }

    /// The members that refer to `m` directly with their current names and todo reasons, in
    /// one query, sorted by name as `items_sorted` sorts them.
    fn dependents_of(&self, m: MemberRef) -> Result<Vec<Dependent>, Diagnostic> {
        let mut stmt = self
            .conn
            .prepare(
                "SELECT d.from_hash, d.from_idx, mb.kind, n.name, t.reason
                 FROM deps d
                 JOIN members mb ON mb.hash = d.from_hash AND mb.idx = d.from_idx
                 LEFT JOIN names n ON n.kind = mb.kind AND n.hash = d.from_hash AND n.idx = d.from_idx
                 LEFT JOIN todo t ON t.kind = n.kind AND t.name = n.name
                 WHERE d.to_hash = ?1 AND d.to_idx = ?2
                 ORDER BY d.from_hash, d.from_idx, n.name",
            )
            .map_err(internal)?;
        let rows = stmt
            .query_map(params![&m.hash.0[..], m.idx], |r| {
                Ok((
                    member_at(r, 0)?,
                    r.get::<_, String>(2)?,
                    r.get::<_, Option<String>>(3)?,
                    r.get::<_, Option<String>>(4)?,
                ))
            })
            .map_err(internal)?;
        let mut out = Vec::new();
        for row in rows {
            let (at, kind, name, todo) = row.map_err(internal)?;
            let name = match name {
                Some(n) => n,
                None => unnamed(&self.conn, at)?,
            };
            out.push(Dependent {
                kind: Kind::parse(&kind)?,
                name,
                at,
                todo,
            });
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }
}
