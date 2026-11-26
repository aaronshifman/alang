//! The check cache's rows (`checks`, `counterexamples`, `adequacy`), a snapshot of the image to
//! check on, and merging what a check wrote on the snapshot back into the image (C5b).

use std::collections::{HashMap, HashSet};
use std::time::Duration;

use rusqlite::backup::Backup;
use rusqlite::{Connection, OptionalExtension, params};

use alang_syntax::Diagnostic;

use crate::codebase::Codebase;
use crate::db::{
    CheckRecord, DbResult, MemberRef, add_counterexample, get_check, hash_of, internal, put_check,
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

/// An implementation as `checks` keys it: an empty hash for none (see `db::impl_key`).
fn impl_of(hash: Vec<u8>, idx: u32) -> DbResult<Option<MemberRef>> {
    if hash.is_empty() {
        return Ok(None);
    }
    Ok(Some(MemberRef {
        hash: hash_of(hash)?,
        idx,
    }))
}

fn all_checks(conn: &Connection) -> DbResult<Vec<CheckRecord>> {
    let mut stmt = conn
        .prepare(
            "SELECT prop_hash, prop_idx, impl_hash, impl_idx, status, trials, seed, counterexample,
                    fault, discarded, evidence, bound, complete
             FROM checks ORDER BY rowid",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map([], |r| {
            Ok((
                r.get::<_, Vec<u8>>(0)?,
                r.get::<_, u32>(1)?,
                r.get::<_, Vec<u8>>(2)?,
                r.get::<_, u32>(3)?,
                CheckRecord {
                    // Filled in below, once the hashes are checked.
                    prop: MemberRef {
                        hash: Hash([0; 32]),
                        idx: 0,
                    },
                    implementation: None,
                    status: r.get(4)?,
                    trials: r.get(5)?,
                    seed: r.get::<_, i64>(6)? as u64,
                    counterexample: r.get(7)?,
                    fault: r.get(8)?,
                    discarded: r.get(9)?,
                    evidence: r.get(10)?,
                    bound: r.get(11)?,
                    complete: r.get(12)?,
                },
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (ph, pi, ih, ii, mut rec) = row.map_err(internal)?;
        rec.prop = MemberRef {
            hash: hash_of(ph)?,
            idx: pi,
        };
        rec.implementation = impl_of(ih, ii)?;
        out.push(rec);
    }
    Ok(out)
}

fn all_counterexamples(conn: &Connection) -> DbResult<Vec<(MemberRef, String)>> {
    let mut stmt = conn
        .prepare("SELECT prop_hash, prop_idx, args FROM counterexamples ORDER BY rowid")
        .map_err(internal)?;
    let rows = stmt
        .query_map([], |r| {
            Ok((
                r.get::<_, Vec<u8>>(0)?,
                r.get::<_, u32>(1)?,
                r.get::<_, String>(2)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (h, i, args) = row.map_err(internal)?;
        out.push((
            MemberRef {
                hash: hash_of(h)?,
                idx: i,
            },
            args,
        ));
    }
    Ok(out)
}

fn all_adequacy(conn: &Connection) -> DbResult<Vec<AdequacyRow>> {
    let mut stmt = conn
        .prepare(
            "SELECT spec_key, impl_hash, impl_idx, config, trials, result FROM adequacy ORDER BY rowid",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map([], |r| {
            Ok((
                r.get::<_, Vec<u8>>(0)?,
                r.get::<_, Vec<u8>>(1)?,
                r.get::<_, u32>(2)?,
                r.get::<_, String>(3)?,
                r.get::<_, u32>(4)?,
                r.get::<_, String>(5)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (k, h, i, config, trials, result) = row.map_err(internal)?;
        out.push(AdequacyRow {
            spec_key: hash_of(k)?,
            subject: MemberRef {
                hash: hash_of(h)?,
                idx: i,
            },
            config,
            trials,
            result,
        });
    }
    Ok(out)
}

fn get_adequacy(conn: &Connection, key: &AdequacyRow) -> DbResult<Option<AdequacyRow>> {
    conn.query_row(
        "SELECT trials, result FROM adequacy
         WHERE spec_key = ?1 AND impl_hash = ?2 AND impl_idx = ?3 AND config = ?4",
        params![
            &key.spec_key.0[..],
            &key.subject.hash.0[..],
            key.subject.idx,
            key.config
        ],
        |r| {
            Ok(AdequacyRow {
                trials: r.get(0)?,
                result: r.get(1)?,
                ..key.clone()
            })
        },
    )
    .optional()
    .map_err(internal)
}

fn put_adequacy(conn: &Connection, a: &AdequacyRow) -> DbResult<()> {
    conn.execute(
        "INSERT OR REPLACE INTO adequacy (spec_key, impl_hash, impl_idx, config, trials, result)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        params![
            &a.spec_key.0[..],
            &a.subject.hash.0[..],
            a.subject.idx,
            a.config,
            a.trials,
            a.result
        ],
    )
    .map_err(internal)?;
    Ok(())
}

impl Codebase {
    /// A copy of the image in memory, to check on off the worker (C5b): SQLite's backup API
    /// copies every page in one step. Writes to the copy never reach the image; what a check
    /// wrote is merged back with [`Codebase::merge_cache`].
    pub fn snapshot(&self) -> Result<Codebase, Diagnostic> {
        let mut conn = Connection::open_in_memory().map_err(internal)?;
        Backup::new(&self.conn, &mut conn)
            .and_then(|b| b.run_to_completion(i32::MAX, Duration::ZERO, None))
            .map_err(internal)?;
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
            let take = match get_adequacy(&tx, &w.after)? {
                None => true,
                Some(c) if Some(&c) == w.before.as_ref() => true,
                Some(c) => c.trials <= w.after.trials,
            };
            if take {
                put_adequacy(&tx, &w.after)?;
            }
        }
        tx.commit().map_err(internal)
    }
}
