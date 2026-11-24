//! Rollback-only work (mutation testing), dependency reachability, and the adequacy cache.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use rusqlite::{OptionalExtension, params};

use alang_syntax::Diagnostic;

use crate::codebase::{Codebase, not_found};
use crate::db::{Kind, MemberRef, dependencies, get_name, internal};
use crate::hash::Hash;

impl Codebase {
    /// Runs `f` inside a savepoint that is always rolled back, even if `f` panics: nothing `f`
    /// does persists. Mutations inside it nest (they use savepoints). Never exposed over MCP.
    pub fn scratch<R>(&mut self, f: impl FnOnce(&mut Codebase) -> R) -> Result<R, Diagnostic> {
        let outermost = self.conn.is_autocommit();
        self.conn
            .execute_batch("SAVEPOINT alang_scratch")
            .map_err(internal)?;
        let r = catch_unwind(AssertUnwindSafe(|| f(self)));
        let undo = self
            .conn
            .execute_batch("ROLLBACK TO alang_scratch; RELEASE alang_scratch")
            .map_err(internal);
        // If undoing the savepoint failed, the outermost scratch must still not leave the
        // connection inside an open transaction (later mutations would silently never commit),
        // so it abandons the whole transaction. Nothing outside the scratch is lost, since it
        // began the transaction. An inner scratch leaves that to the outer one. Not tested:
        // making `ROLLBACK TO`/`RELEASE` fail needs fault injection.
        if undo.is_err() && outermost && !self.conn.is_autocommit() {
            let _ = self.conn.execute_batch("ROLLBACK");
        }
        match r {
            Ok(v) => undo.map(|()| v),
            Err(p) => resume_unwind(p),
        }
    }

    /// Runs `f` inside a savepoint that is kept when `f` returns `Ok` and rolled back when it
    /// returns `Err` or panics: a `scratch` that commits on success (libraries plan D5).
    pub(crate) fn atomically<R>(
        &mut self,
        f: impl FnOnce(&mut Codebase) -> Result<R, Vec<Diagnostic>>,
    ) -> Result<R, Vec<Diagnostic>> {
        let outermost = self.conn.is_autocommit();
        self.conn
            .execute_batch("SAVEPOINT alang_atomic")
            .map_err(|e| vec![internal(e)])?;
        let r = catch_unwind(AssertUnwindSafe(|| f(self)));
        let end = match &r {
            Ok(Ok(_)) => "RELEASE alang_atomic",
            _ => "ROLLBACK TO alang_atomic; RELEASE alang_atomic",
        };
        let done = self.conn.execute_batch(end).map_err(internal);
        // As in `scratch`: never leave the connection inside a transaction this call began.
        if done.is_err() && outermost && !self.conn.is_autocommit() {
            let _ = self.conn.execute_batch("ROLLBACK");
        }
        match r {
            Ok(v) => done.map_err(|d| vec![d]).and(v),
            Err(p) => resume_unwind(p),
        }
    }

    /// Whether the current `(kind, from)` reaches the definition `target`, directly or through
    /// other members.
    pub fn depends_on(&self, kind: Kind, from: &str, target: &str) -> Result<bool, Diagnostic> {
        let start = get_name(&self.conn, kind, from)?.ok_or_else(|| not_found(&self.conn, from))?;
        let goal = get_name(&self.conn, Kind::Term, target)?
            .ok_or_else(|| not_found(&self.conn, target))?;
        let mut seen = BTreeSet::new();
        let mut todo = vec![start];
        while let Some(m) = todo.pop() {
            for d in dependencies(&self.conn, m)? {
                if d == goal {
                    return Ok(true);
                }
                if seen.insert(d) {
                    todo.push(d);
                }
            }
        }
        Ok(false)
    }

    /// The cached adequacy result for `(spec_key, subject)`: its trials and JSON. A record made
    /// under a different `config` fingerprint (mutant cap, operator set, seed) is a miss.
    pub fn adequacy_record(
        &self,
        spec_key: Hash,
        subject: MemberRef,
        config: &str,
    ) -> Result<Option<(u32, String)>, Diagnostic> {
        self.conn
            .query_row(
                "SELECT trials, result FROM adequacy WHERE spec_key = ?1 AND impl_hash = ?2 AND impl_idx = ?3 AND config = ?4",
                params![&spec_key.0[..], &subject.hash.0[..], subject.idx, config],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()
            .map_err(internal)
    }

    /// Caches the adequacy result for `(spec_key, subject)` under `config`, replacing any earlier
    /// one under the same config. Records under other configs are kept.
    pub fn record_adequacy(
        &mut self,
        spec_key: Hash,
        subject: MemberRef,
        config: &str,
        trials: u32,
        result: &str,
    ) -> Result<(), Diagnostic> {
        self.conn
            .execute(
                "INSERT OR REPLACE INTO adequacy (spec_key, impl_hash, impl_idx, config, trials, result) VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
                params![&spec_key.0[..], &subject.hash.0[..], subject.idx, config, trials, result],
            )
            .map_err(internal)?;
        Ok(())
    }
}
