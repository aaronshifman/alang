//! Rollback-only work (mutation testing), dependency reachability, and the adequacy cache.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use alang_syntax::Diagnostic;

use crate::codebase::{Codebase, not_found};
use crate::db::{Kind, MemberRef, dependencies, get_adequacy, get_name, internal, put_adequacy};
use crate::hash::Hash;

impl Codebase {
    /// Runs `f` inside a savepoint that is always rolled back, even if `f` panics: nothing `f`
    /// does persists. Mutations inside it nest (they use savepoints). Over MCP only through
    /// [`Codebase::dry_run`] (W1a).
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

    /// Runs `f` (a mutation, and whatever must see its result, such as its checks) inside a
    /// savepoint that is always rolled back (W1a §1): `f`'s own result or errors, exactly as
    /// the real call gives them, with nothing kept. `define`, `update` and `fill` take
    /// `dry_run` through this.
    pub fn dry_run<R>(
        &mut self,
        f: impl FnOnce(&mut Codebase) -> Result<R, Vec<Diagnostic>>,
    ) -> Result<R, Vec<Diagnostic>> {
        self.scratch(f).map_err(|d| vec![d])?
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

    /// Runs `f` on the connection inside a savepoint that is always rolled back, even if `f`
    /// panics: a `scratch` for `&self`, so a check (a debug session's redefinition, D2c B1)
    /// leaves the store as it was. It nests inside `scratch`, `atomically` and other savepoints.
    pub(crate) fn rolled_back<R>(
        &self,
        f: impl FnOnce(&rusqlite::Connection) -> R,
    ) -> Result<R, Diagnostic> {
        let outermost = self.conn.is_autocommit();
        self.conn
            .execute_batch("SAVEPOINT alang_rolled_back")
            .map_err(internal)?;
        let r = catch_unwind(AssertUnwindSafe(|| f(&self.conn)));
        let undo = self
            .conn
            .execute_batch("ROLLBACK TO alang_rolled_back; RELEASE alang_rolled_back")
            .map_err(internal);
        // As in `scratch`: never leave the connection inside a transaction this call began.
        if undo.is_err() && outermost && !self.conn.is_autocommit() {
            let _ = self.conn.execute_batch("ROLLBACK");
        }
        match r {
            Ok(v) => undo.map(|()| v),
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
        get_adequacy(&self.conn, spec_key, subject, config)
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
        put_adequacy(&self.conn, spec_key, subject, config, trials, result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn has(c: &Codebase, name: &str) -> bool {
        c.view(name).is_ok()
    }

    fn fail() -> Vec<Diagnostic> {
        vec![Diagnostic::new("test.fail", "fails")]
    }

    #[test]
    fn atomically_keeps_ok_and_undoes_err() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.atomically(|c| c.define("(def a 1)")).unwrap();
        assert!(has(&c, "a"));
        assert!(c.conn.is_autocommit());
        let r: Result<(), _> = c.atomically(|c| {
            c.define("(def b 1)")?;
            Err(fail())
        });
        assert_eq!(r.unwrap_err()[0].code, "test.fail");
        assert!(!has(&c, "b"));
        assert!(c.conn.is_autocommit());
        // A panic undoes too, and is passed on.
        let p = catch_unwind(AssertUnwindSafe(|| {
            let _ = c.atomically(|c| -> Result<(), Vec<Diagnostic>> {
                c.define("(def p 1)").unwrap();
                panic!("boom")
            });
        }));
        assert!(p.is_err());
        assert!(!has(&c, "p"));
        assert!(c.conn.is_autocommit());
    }

    #[test]
    fn atomically_nests_in_itself() {
        let mut c = Codebase::open_in_memory().unwrap();
        // An inner Err undoes only the inner work.
        c.atomically(|c| {
            c.define("(def outer 1)")?;
            let inner: Result<(), _> = c.atomically(|c| {
                c.define("(def inner 1)")?;
                Err(fail())
            });
            assert!(inner.is_err());
            assert!(!has(c, "inner"));
            Ok(())
        })
        .unwrap();
        assert!(has(&c, "outer"));
        assert!(!has(&c, "inner"));
        assert!(c.conn.is_autocommit());
        // An outer Err undoes an inner Ok.
        let r: Result<(), _> = c.atomically(|c| {
            c.atomically(|c| c.define("(def kept-inside 1)"))?;
            assert!(has(c, "kept-inside"));
            Err(fail())
        });
        assert!(r.is_err());
        assert!(!has(&c, "kept-inside"));
        assert!(c.conn.is_autocommit());
    }

    #[test]
    fn atomically_nests_in_scratch() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.scratch(|c| {
            c.atomically(|c| c.define("(def s 1)")).unwrap();
            assert!(has(c, "s"));
            let r: Result<(), _> = c.atomically(|c| {
                c.define("(def t 1)")?;
                Err(fail())
            });
            assert!(r.is_err());
            assert!(!has(c, "t"));
        })
        .unwrap();
        assert!(!has(&c, "s"), "scratch undoes what atomically kept");
        assert!(c.conn.is_autocommit());
    }
}
