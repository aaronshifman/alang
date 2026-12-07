//! The server's breakpoints (debugger D2a, B9): set before or during debug sessions, held in
//! memory (lost when the server stops), and applied to every session. Each sticks to the
//! member its path named when it was set: a rename changes the path's name part; an `update`
//! of the name moves it to the new definition when the path (and its `when`) still works
//! there, and otherwise leaves it orphaned on the old one, listed but never hit.

use std::collections::BTreeMap;

use alang_interp::debug::BreakSpec;
use alang_store::{BreakTarget, Codebase, EvalContext, ProbeAt};
use alang_syntax::Diagnostic;

/// The server's breakpoints (B9).
#[derive(Default)]
pub struct Breaks {
    /// The last id handed out (ids start at 1).
    next: u32,
    /// Bumped on every change: a session re-reads the specs when it has seen an older one.
    version: u64,
    /// The image generation the breakpoints were last resolved at.
    generation: Option<u64>,
    list: BTreeMap<u32, Break>,
}

/// One breakpoint.
pub struct Break {
    pub id: u32,
    /// The name part of its path: the definition's current name (a rename changes it).
    name: String,
    /// The path after the name (empty for a bare name, the entry).
    rest: String,
    /// What the path resolved to: the member it sticks to, and where in it it stops.
    pub target: BreakTarget,
    /// A Bool expression: it stops only when it is true (B4).
    pub when: Option<String>,
    /// `when` did not type for every instance, because of the frame's type variables: it is
    /// typed at each hit's paused instance (B4).
    pub per_hit: bool,
    /// Why it no longer applies (its definition was updated without its path, or removed): it
    /// never hits.
    pub orphaned: Option<String>,
}

impl Break {
    /// Its path, as set, with its name part following renames.
    pub fn path(&self) -> String {
        format!("{}{}", self.name, self.rest)
    }

    /// What a session holds for it.
    fn spec(&self) -> BreakSpec {
        BreakSpec {
            id: self.id,
            member: self.target.member,
            at: self.target.at.clone(),
            node: self.target.node,
            when: self.when.clone(),
        }
    }
}

/// Types `when` at `target` for every instance (B4): `Ok(false)` when it types as a Bool,
/// `Ok(true)` when it fails only because of the frame's type variables (typed per hit), else
/// the errors.
fn typing(
    cb: &Codebase,
    cx: &EvalContext,
    target: &BreakTarget,
    when: &str,
) -> Result<bool, Vec<Diagnostic>> {
    let (h, i) = target.member;
    let at = ProbeAt::Member(h, i);
    match cb.debug_probe(cx, at, target.node, when) {
        Ok(p) if p.type_text == "Bool" => Ok(false),
        Ok(p) => Err(vec![
            Diagnostic::new(
                "debug.condition_type",
                format!(
                    "a breakpoint's `when` must be a Bool; `{when}` is {}",
                    p.type_text
                ),
            )
            .hint("compare it to something, e.g. `(eq x 3)`"),
        ]),
        Err(ds) => {
            let poly = ds
                .iter()
                .any(|d| cb.debug_polymorphic(cx, at, target.node, d, &[]).is_some());
            if poly { Ok(true) } else { Err(ds) }
        }
    }
}

impl Breaks {
    /// Sets a breakpoint at `path` (B1), its `when` typed now (B4): refused when the path
    /// names no node that runs, or `when` fails to type for a reason other than the frame's
    /// type variables. Resolved against the codebase as it is: call [`Breaks::refresh`] first.
    pub fn add(
        &mut self,
        cb: &Codebase,
        path: &str,
        when: Option<String>,
    ) -> Result<&Break, Vec<Diagnostic>> {
        let cx = cb.eval_context().map_err(|d| vec![d])?;
        let target = cb.debug_break_at(&cx, path)?;
        let per_hit = match &when {
            Some(w) => typing(cb, &cx, &target, w)?,
            None => false,
        };
        self.next += 1;
        self.version += 1;
        let id = self.next;
        let b = Break {
            id,
            name: target.name.clone(),
            rest: path[target.name.len()..].to_string(),
            target,
            when,
            per_hit,
            orphaned: None,
        };
        Ok(self.list.entry(id).or_insert(b))
    }

    /// Removes breakpoint `id`; whether there was one.
    pub fn remove(&mut self, id: u32) -> bool {
        let removed = self.list.remove(&id).is_some();
        if removed {
            self.version += 1;
        }
        removed
    }

    /// Re-resolves every breakpoint when the image changed since the last call (B9): one whose
    /// member still has a current name follows it (a rename); otherwise its path is resolved
    /// again, and if it now names another member (its definition was updated) it moves there
    /// when its `when` still types, else it is orphaned, as it is when its path names nothing.
    pub fn refresh(&mut self, cb: &Codebase, generation: u64) {
        if self.generation == Some(generation) {
            return;
        }
        let Ok(cx) = cb.eval_context() else {
            // Left unresolved: the next call tries again.
            return;
        };
        self.generation = Some(generation);
        let mut changed = false;
        for b in self.list.values_mut() {
            changed |= refresh_one(cb, &cx, b);
        }
        if changed {
            self.version += 1;
        }
    }

    /// Changes with every add, removal and change [`Breaks::refresh`] makes.
    pub fn version(&self) -> u64 {
        self.version
    }

    /// What sessions get: every breakpoint not orphaned.
    pub fn specs(&self) -> Vec<BreakSpec> {
        self.list
            .values()
            .filter(|b| b.orphaned.is_none())
            .map(Break::spec)
            .collect()
    }

    /// Every breakpoint, by id.
    pub fn list(&self) -> impl Iterator<Item = &Break> {
        self.list.values()
    }
}

/// `Breaks::refresh` for one breakpoint; whether it changed.
fn refresh_one(cb: &Codebase, cx: &EvalContext, b: &mut Break) -> bool {
    // Its name still names its member: unchanged. (A member can have several names, aliases
    // with one body; `term_name` gives one of them, which need not be the one it was set by.)
    if b.orphaned.is_none() && cx.resolver().term(&b.name) == Some(b.target.member) {
        return false;
    }
    let (h, i) = b.target.member;
    // The member's current name, if it still has one (a definition's: a property or law
    // keeps its path, below).
    let named = cb
        .term_name(&h, i)
        .ok()
        .filter(|n| cx.resolver().term(n) == Some(b.target.member));
    if let Some(name) = named {
        if name == b.name && b.orphaned.is_none() {
            return false;
        }
        // Renamed (or named again): the path's name part follows.
        if let Ok(t) = cb.debug_break_at(cx, &format!("{name}{}", b.rest))
            && t.member == b.target.member
        {
            b.name = name;
            b.target = t;
            b.orphaned = None;
            return true;
        }
    }
    let why = match cb.debug_break_at(cx, &b.path()) {
        Ok(t) if t.member == b.target.member => {
            let changed = b.orphaned.is_some() || t != b.target;
            b.target = t;
            b.orphaned = None;
            return changed;
        }
        // Its name now names another member: the definition was updated.
        Ok(t) => {
            let typed = match b.when.as_deref() {
                Some(w) => typing(cb, cx, &t, w).map(Some),
                None => Ok(None),
            };
            match typed {
                Ok(per_hit) => {
                    b.per_hit = per_hit == Some(true);
                    b.target = t;
                    b.orphaned = None;
                    return true;
                }
                Err(ds) => format!(
                    "`{}` was updated and its `when` no longer types there: {}",
                    b.name,
                    first(&ds)
                ),
            }
        }
        Err(ds) => format!("`{}` changed: {}", b.name, first(&ds)),
    };
    let changed = b.orphaned.as_deref() != Some(why.as_str());
    b.orphaned = Some(why);
    changed
}

/// The first diagnostic's message.
fn first(ds: &[Diagnostic]) -> &str {
    ds.first().map_or("", |d| d.message.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn codebase(defs: &str) -> Codebase {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(defs).unwrap();
        cb
    }

    #[test]
    fn ids_versions_and_specs() {
        let cb = codebase("(def g (fn (n) (* n 2)))\n(def k (fn (x) x))");
        let mut bs = Breaks::default();
        bs.refresh(&cb, 0);
        assert_eq!(bs.version(), 0);
        assert_eq!(bs.add(&cb, "g/body/fn-body", None).unwrap().id, 1);
        let b = bs.add(&cb, "k", Some("(> x 1)".into())).unwrap();
        assert_eq!((b.id, b.per_hit, b.path()), (2, true, "k".to_string()));
        assert_eq!(bs.version(), 2);
        // Refused: nothing is set, and the version stays.
        assert!(bs.add(&cb, "g", Some("n".into())).is_err());
        assert_eq!(bs.version(), 2);
        let ids: Vec<u32> = bs.specs().iter().map(|s| s.id).collect();
        assert_eq!(ids, [1, 2]);
        assert!(bs.remove(1));
        assert!(!bs.remove(1));
        assert_eq!(bs.version(), 3);
        // Ids are never reused.
        assert_eq!(bs.add(&cb, "g", None).unwrap().id, 3);
        assert_eq!(bs.version(), 4);
        // A new generation with nothing changed in the image: the refresh changes nothing, so
        // the version stays at the add's.
        bs.refresh(&cb, 1);
        assert_eq!(bs.version(), 4);
    }

    #[test]
    fn a_breakpoint_set_through_an_alias_keeps_its_name() {
        // Identical bodies share a hash: `a` and `b` name one member.
        let cb = codebase("(def a (fn (n) (* n 2)))\n(def b (fn (n) (* n 2)))");
        let cx = cb.eval_context().unwrap();
        assert_eq!(cx.resolver().term("a"), cx.resolver().term("b"));
        let mut bs = Breaks::default();
        // (A deeper path is spelt with the name the member's source map uses, one of them.)
        bs.add(&cb, "a", None).unwrap();
        bs.add(&cb, "b", None).unwrap();
        bs.refresh(&cb, 1);
        assert_eq!(bs.version(), 2);
        let paths: Vec<String> = bs.list().map(Break::path).collect();
        assert_eq!(paths, ["a", "b"]);
    }

    #[test]
    fn a_when_that_no_longer_types_orphans_and_an_update_back_revives() {
        let mut cb = codebase("(def g (fn (n) (* n 2)))");
        let mut bs = Breaks::default();
        bs.refresh(&cb, 0);
        let old = bs
            .add(&cb, "g/body/fn-body", Some("(> n 1)".into()))
            .unwrap()
            .target
            .clone();
        // `n` is a Bool now: the path is there, but the `when` does not type.
        cb.update("g", "(def g (fn (n) (if n 1 2)))").unwrap();
        bs.refresh(&cb, 1);
        let b = bs.list().next().unwrap();
        assert!(
            b.orphaned.as_deref().unwrap().contains("no longer types"),
            "{:?}",
            b.orphaned
        );
        assert_eq!(b.target, old);
        assert_eq!(bs.specs(), []);
        // The old definition back (its hash again): the breakpoint applies again.
        cb.update("g", "(def g (fn (n) (* n 2)))").unwrap();
        bs.refresh(&cb, 2);
        let b = bs.list().next().unwrap();
        assert_eq!((&b.orphaned, &b.target), (&None, &old));
        assert_eq!(bs.specs().len(), 1);
    }

    #[test]
    fn a_rename_is_followed_and_a_vanished_name_orphans() {
        let mut cb = codebase("(def g (fn (n) (* n 2)))");
        let mut bs = Breaks::default();
        bs.add(&cb, "g/body/fn-body/arg[1]", None).unwrap();
        cb.rename(alang_store::Kind::Term, "g", "h").unwrap();
        bs.refresh(&cb, 1);
        assert_eq!(bs.version(), 2);
        let b = bs.list().next().unwrap();
        assert_eq!(
            (b.path(), &b.orphaned),
            ("h/body/fn-body/arg[1]".into(), &None)
        );
        // The same generation again: not re-resolved.
        bs.refresh(&cb, 1);
        assert_eq!(bs.version(), 2);
        cb.update("h", "(def h (fn (n) n))").unwrap();
        bs.refresh(&cb, 2);
        let b = bs.list().next().unwrap();
        assert!(
            b.orphaned
                .as_deref()
                .unwrap()
                .contains("h/body/fn-body/arg[1]")
        );
        assert_eq!(bs.specs(), []);
    }
}
