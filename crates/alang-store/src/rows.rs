//! The check cache's rows (`checks`, `counterexamples`, `adequacy`), a snapshot of the image to
//! check on, and merging what a check wrote on the snapshot back into the image (C5b).

use std::collections::{HashMap, HashSet};

use rusqlite::Connection;
use rusqlite::backup::{Backup, StepResult};

use alang_syntax::Diagnostic;

use crate::codebase::Codebase;
use crate::db::{
    CHECK_FIELDS, CheckRecord, DbResult, MemberRef, add_counterexample, check_at, get_adequacy,
    get_check, impl_of, internal, member_at, put_adequacy, put_check,
};
use crate::hash::Hash;

/// A cached adequacy result: `spec_key`'s properties against mutants of `subject`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdequacyRow {
    pub spec_key: Hash,
    pub subject: MemberRef,
    /// The configuration fingerprint the result was found under.
    pub config: String,
    pub trials: u32,
    /// The result, as JSON.
    pub result: String,
}

/// Every row of an image's check cache.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CacheRows {
    pub checks: Vec<CheckRecord>,
    /// `(prop, args)`, oldest first.
    pub counterexamples: Vec<(MemberRef, String)>,
    pub adequacy: Vec<AdequacyRow>,
}

/// A row a check wrote, with the row it replaced (`None`: there was none).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written<T> {
    pub before: Option<T>,
    pub after: T,
}

/// What a check wrote to an image's cache: new or changed rows.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CacheDelta {
    pub checks: Vec<Written<CheckRecord>>,
    /// The new counterexamples, oldest first.
    pub counterexamples: Vec<(MemberRef, String)>,
    pub adequacy: Vec<Written<AdequacyRow>>,
}

impl CacheDelta {
    /// Whether the check wrote nothing new: there is nothing to merge.
    pub fn is_empty(&self) -> bool {
        self.checks.is_empty() && self.counterexamples.is_empty() && self.adequacy.is_empty()
    }
}

fn check_key(r: &CheckRecord) -> (MemberRef, Option<MemberRef>) {
    (r.prop, r.implementation)
}

fn adequacy_key(r: &AdequacyRow) -> (Hash, MemberRef, &str) {
    (r.spec_key, r.subject, r.config.as_str())
}

impl CacheRows {
    /// The rows of `self` that `before` lacks or holds differently. Rows only `before` has are
    /// ignored: checking never deletes cache rows.
    pub fn since(&self, before: &CacheRows) -> CacheDelta {
        let old_checks: HashMap<_, _> = before.checks.iter().map(|r| (check_key(r), r)).collect();
        let old_cx: HashSet<_> = before.counterexamples.iter().collect();
        let old_ade: HashMap<_, _> = before
            .adequacy
            .iter()
            .map(|r| (adequacy_key(r), r))
            .collect();
        CacheDelta {
            checks: self
                .checks
                .iter()
                .filter_map(|r| changed(old_checks.get(&check_key(r)).copied(), r))
                .collect(),
            counterexamples: self
                .counterexamples
                .iter()
                .filter(|c| !old_cx.contains(c))
                .cloned()
                .collect(),
            adequacy: self
                .adequacy
                .iter()
                .filter_map(|r| changed(old_ade.get(&adequacy_key(r)).copied(), r))
                .collect(),
        }
    }
}

fn changed<T: Clone + PartialEq>(before: Option<&T>, after: &T) -> Option<Written<T>> {
    (before != Some(after)).then(|| Written {
        before: before.cloned(),
        after: after.clone(),
    })
}

fn all_checks(conn: &Connection) -> DbResult<Vec<CheckRecord>> {
    let mut stmt = conn
        .prepare(&format!(
            "SELECT prop_hash, prop_idx, impl_hash, impl_idx, {CHECK_FIELDS} FROM checks ORDER BY rowid"
        ))
        .map_err(internal)?;
    stmt.query_map([], |r| check_at(r, 4, member_at(r, 0)?, impl_of(r, 2)?))
        .and_then(|rows| rows.collect())
        .map_err(internal)
}

fn all_counterexamples(conn: &Connection) -> DbResult<Vec<(MemberRef, String)>> {
    let mut stmt = conn
        .prepare("SELECT prop_hash, prop_idx, args FROM counterexamples ORDER BY rowid")
        .map_err(internal)?;
    stmt.query_map([], |r| Ok((member_at(r, 0)?, r.get(2)?)))
        .and_then(|rows| rows.collect())
        .map_err(internal)
}

fn all_adequacy(conn: &Connection) -> DbResult<Vec<AdequacyRow>> {
    let mut stmt = conn
        .prepare(
            "SELECT spec_key, impl_hash, impl_idx, config, trials, result FROM adequacy ORDER BY rowid",
        )
        .map_err(internal)?;
    stmt.query_map([], |r| {
        Ok(AdequacyRow {
            spec_key: Hash(r.get(0)?),
            subject: member_at(r, 1)?,
            config: r.get(3)?,
            trials: r.get(4)?,
            result: r.get(5)?,
        })
    })
    .and_then(|rows| rows.collect())
    .map_err(internal)
}

impl Codebase {
    /// A copy of the image in memory, to check on off the worker (C5b): SQLite's backup API
    /// copies every page in one step. Writes to the copy never reach the image; what a check
    /// wrote is merged back with [`Codebase::merge_cache`]. The copy includes this connection's
    /// uncommitted writes, so take it outside any transaction. If another connection holds a
    /// lock on the image, this fails once the busy timeout runs out, rather than retrying forever.
    pub fn snapshot(&self) -> Result<Codebase, Diagnostic> {
        debug_assert!(self.conn.is_autocommit(), "a snapshot inside a transaction");
        let mut conn = Connection::open_in_memory().map_err(internal)?;
        let step = Backup::new(&self.conn, &mut conn)
            .and_then(|b| b.step(-1))
            .map_err(internal)?;
        if step != StepResult::Done {
            return Err(internal("the image is busy; try again"));
        }
        Ok(Codebase {
            conn,
            lenient: false,
        })
    }

    /// Every row of the check cache.
    pub fn cache_rows(&self) -> Result<CacheRows, Diagnostic> {
        Ok(CacheRows {
            checks: all_checks(&self.conn)?,
            counterexamples: all_counterexamples(&self.conn)?,
            adequacy: all_adequacy(&self.conn)?,
        })
    }

    /// Merges `delta` (what a check wrote on a snapshot of this image) into the image, in one
    /// savepoint: an error or a panic leaves the image as it was.
    ///
    /// A `checks` row is written when the image has no row for its key, or still has the row
    /// the snapshot started from (`before`). When the image's row changed meanwhile (another
    /// check wrote it), `prefer_incoming(current, incoming)` decides. Counterexamples are
    /// added (a union). An adequacy row written meanwhile is kept if it has more trials.
    /// Rows of members that are no longer current are merged too: they are valid cache entries.
    pub fn merge_cache(
        &mut self,
        delta: &CacheDelta,
        mut prefer_incoming: impl FnMut(&CheckRecord, &CheckRecord) -> bool,
    ) -> Result<(), Diagnostic> {
        let tx = self.conn.savepoint().map_err(internal)?;
        for w in &delta.checks {
            let current = get_check(&tx, w.after.prop, w.after.implementation)?;
            let take = match &current {
                None => true,
                Some(c) if Some(c) == w.before.as_ref() => true,
                Some(c) if *c == w.after => false,
                Some(c) => prefer_incoming(c, &w.after),
            };
            if take {
                put_check(&tx, &w.after)?;
            }
        }
        for (prop, args) in &delta.counterexamples {
            add_counterexample(&tx, *prop, args)?;
        }
        for w in &delta.adequacy {
            let a = &w.after;
            let current =
                get_adequacy(&tx, a.spec_key, a.subject, &a.config)?.map(|(trials, result)| {
                    AdequacyRow {
                        trials,
                        result,
                        ..a.clone()
                    }
                });
            let take = match current {
                None => true,
                Some(c) if Some(&c) == w.before.as_ref() => true,
                Some(c) => c.trials <= a.trials,
            };
            if take {
                put_adequacy(&tx, a.spec_key, a.subject, &a.config, a.trials, &a.result)?;
            }
        }
        tx.commit().map_err(internal)
    }
}
