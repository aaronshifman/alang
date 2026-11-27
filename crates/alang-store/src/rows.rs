//! The check cache's rows (`checks`, `counterexamples`, `adequacy`, `proofs`,
//! `modular_proofs`, `precondition_checks`), a snapshot of the image to check on, and merging what a check wrote on
//! the snapshot back into the image (C5b).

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
use crate::modular::{ModularRecord, all_modular, delete_modular, get_modular, put_modular};
use crate::preconds::{PreconditionRecord, all_preconditions, get_precondition, put_precondition};
use crate::proofs::{ProofRecord, all_proofs, delete_proof, get_proof, put_proof};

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
    pub proofs: Vec<ProofRecord>,
    /// Modular proofs (V6 A9), oldest first.
    pub modular_proofs: Vec<ModularRecord>,
    /// Call-site precondition checks (V6 A12), oldest first.
    pub preconditions: Vec<PreconditionRecord>,
}

/// A row a check wrote, with the row it replaced (`None`: there was none).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written<T> {
    pub before: Option<T>,
    pub after: T,
}

/// What a check wrote to an image's cache: new or changed rows, and the proofs it forgot.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CacheDelta {
    pub checks: Vec<Written<CheckRecord>>,
    /// The new counterexamples, oldest first.
    pub counterexamples: Vec<(MemberRef, String)>,
    pub adequacy: Vec<Written<AdequacyRow>>,
    /// Proofs recorded or replaced.
    pub proofs: Vec<Written<ProofRecord>>,
    /// Proofs forgotten (a proof that failed or was contradicted, V5), as they were.
    pub forgotten_proofs: Vec<ProofRecord>,
    /// Modular proofs recorded or replaced (V6 A9).
    pub modular_proofs: Vec<Written<ModularRecord>>,
    /// Modular proofs forgotten (contradicted, or failed when proved again), as they were.
    pub forgotten_modular: Vec<ModularRecord>,
    /// Precondition checks recorded or replaced (V6 A12); checking never forgets one.
    pub preconditions: Vec<Written<PreconditionRecord>>,
}

impl CacheDelta {
    /// Whether the check wrote nothing new: there is nothing to merge.
    pub fn is_empty(&self) -> bool {
        self.checks.is_empty()
            && self.counterexamples.is_empty()
            && self.adequacy.is_empty()
            && self.proofs.is_empty()
            && self.forgotten_proofs.is_empty()
            && self.modular_proofs.is_empty()
            && self.forgotten_modular.is_empty()
            && self.preconditions.is_empty()
    }
}

fn check_key(r: &CheckRecord) -> (MemberRef, Option<MemberRef>) {
    (r.prop, r.implementation)
}

fn adequacy_key(r: &AdequacyRow) -> (Hash, MemberRef, &str) {
    (r.spec_key, r.subject, r.config.as_str())
}

fn proof_key(r: &ProofRecord) -> (MemberRef, Option<MemberRef>) {
    (r.prop, r.implementation)
}

impl CacheRows {
    /// The rows of `self` that `before` lacks or holds differently. Other rows only `before`
    /// has are ignored, since checking never deletes them, except proofs: a check forgets a
    /// proof that fails (V5), so a proof only `before` has is in `forgotten_proofs`; likewise a
    /// modular proof (V6) is in `forgotten_modular`.
    pub fn since(&self, before: &CacheRows) -> CacheDelta {
        let old_proofs: HashMap<_, _> = before.proofs.iter().map(|r| (proof_key(r), r)).collect();
        let kept_proofs: HashSet<_> = self.proofs.iter().map(proof_key).collect();
        let old_modular: HashMap<_, _> = before.modular_proofs.iter().map(|r| (r.key, r)).collect();
        let kept_modular: HashSet<_> = self.modular_proofs.iter().map(|r| r.key).collect();
        let old_pre: HashMap<_, _> = before
            .preconditions
            .iter()
            .map(|r| ((r.caller, r.key), r))
            .collect();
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
            proofs: self
                .proofs
                .iter()
                .filter_map(|r| changed(old_proofs.get(&proof_key(r)).copied(), r))
                .collect(),
            forgotten_proofs: before
                .proofs
                .iter()
                .filter(|r| !kept_proofs.contains(&proof_key(r)))
                .cloned()
                .collect(),
            modular_proofs: self
                .modular_proofs
                .iter()
                .filter_map(|r| changed(old_modular.get(&r.key).copied(), r))
                .collect(),
            forgotten_modular: before
                .modular_proofs
                .iter()
                .filter(|r| !kept_modular.contains(&r.key))
                .cloned()
                .collect(),
            preconditions: self
                .preconditions
                .iter()
                .filter_map(|r| changed(old_pre.get(&(r.caller, r.key)).copied(), r))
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
            proofs: all_proofs(&self.conn)?,
            modular_proofs: all_modular(&self.conn)?,
            preconditions: all_preconditions(&self.conn)?,
        })
    }

    /// Merges `delta` (what a check wrote on a snapshot of this image) into the image, in one
    /// savepoint: an error or a panic leaves the image as it was.
    ///
    /// A `checks` row is written when the image has no row for its key, or still has the row
    /// the snapshot started from (`before`). When the image's row changed meanwhile (another
    /// check wrote it), `prefer_incoming(current, incoming)` decides. Counterexamples are
    /// added (a union). An adequacy row written meanwhile is kept if it has more trials. A
    /// proof is recorded or forgotten unless the image's row for its key changed meanwhile.
    /// Modular proofs (V6 A9) merge as proofs do, by their query key.
    /// Precondition checks (V6 A12) are recorded as proofs are, by caller and key.
    /// A proof never overrides a `checks` row: a refutation merged next to a proof is a
    /// contradiction that reading the result reports (V5, A16).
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
        // A proof is recorded or forgotten only where the image still has the row (or the lack
        // of one) the snapshot started from. Where it changed meanwhile, another check proved
        // or forgot it, and its row stands: two proofs of one key are equally good, and a
        // forget means that check found the proof wanting.
        for w in &delta.proofs {
            let current = get_proof(&tx, w.after.prop, w.after.implementation)?;
            if current == w.before {
                put_proof(&tx, &w.after)?;
            }
        }
        for gone in &delta.forgotten_proofs {
            let current = get_proof(&tx, gone.prop, gone.implementation)?;
            if current.as_ref() == Some(gone) {
                delete_proof(&tx, gone.prop, gone.implementation)?;
            }
        }
        for w in &delta.modular_proofs {
            if get_modular(&tx, w.after.key)? == w.before {
                put_modular(&tx, &w.after)?;
            }
        }
        for gone in &delta.forgotten_modular {
            if get_modular(&tx, gone.key)?.as_ref() == Some(gone) {
                delete_modular(&tx, gone.key)?;
            }
        }
        for w in &delta.preconditions {
            if get_precondition(&tx, w.after.caller, w.after.key)? == w.before {
                put_precondition(&tx, &w.after)?;
            }
        }
        tx.commit().map_err(internal)
    }
}
