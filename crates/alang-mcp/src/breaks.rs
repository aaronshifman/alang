//! The server's breakpoints (debugger D2a, B9): set before or during debug sessions, held in
//! memory (lost when the server stops), and applied to every session. Each sticks to the
//! member its path named when it was set: a rename changes the path's name part; an `update`
//! of the name moves it to the new definition when the path (and its `when`) still works
//! there, and otherwise leaves it orphaned on the old one, listed but never hit.

use std::collections::BTreeMap;

use alang_interp::debug::{BreakSpec, Edits};
use alang_store::{BreakTarget, Codebase, EvalContext, Hash, ProbeAt, debug_break_in};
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
    typing_at(cb, cx, ProbeAt::Member(h, i), target, when)
}

/// `typing`, in the code `at` (D2c B11: a session's redefinition, or a stored member).
fn typing_at(
    cb: &Codebase,
    cx: &EvalContext,
    at: ProbeAt,
    target: &BreakTarget,
    when: &str,
) -> Result<bool, Vec<Diagnostic>> {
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

    /// What a session with edits `edits` gets (D2c B11, A17), and which breakpoints its edits
    /// retarget. A breakpoint on a member the session redefined (its original, through a
    /// commit's alias) has its path resolved again in the member new calls run now, as the
    /// session's maps locate it: in the redefinition, or, for new code alpha-equal to a stored
    /// member, in that member. Its `when` is typed there, as `add` types it. It moves there
    /// when both work, and is left out (orphaned in this session) otherwise.
    ///
    /// A breakpoint the registry moved onto a member a commit bound (B12) goes back to what
    /// the session runs for that member's original, in the same way: its latest version, or
    /// the original itself (the session never runs the committed member, unless it is that
    /// latest version). Where that fails for a member the session did not redefine (the path
    /// or `when` does not work in the original), the breakpoint is kept as it is, as before the
    /// commit. A breakpoint already on the member the session runs is not retargeted. Every
    /// other breakpoint is as [`Breaks::specs`] gives it.
    pub fn session_specs(
        &self,
        cb: &Codebase,
        cx: &EvalContext,
        edits: &Edits,
    ) -> (Vec<BreakSpec>, Vec<Retarget>) {
        let (mut specs, mut retargets) = (Vec::new(), Vec::new());
        for b in self.list.values().filter(|b| b.orphaned.is_none()) {
            let from = edits.original(b.target.member);
            let latest = edits.latest(from);
            let to = latest.unwrap_or(from);
            if to == b.target.member {
                specs.push(b.spec());
                continue;
            }
            match retarget(cb, cx, edits, b, to) {
                Ok((spec, per_hit)) => {
                    specs.push(spec);
                    retargets.push(Retarget::Moved {
                        id: b.id,
                        from,
                        to,
                        per_hit,
                    });
                }
                Err(_) if latest.is_none() => specs.push(b.spec()),
                Err(why) => retargets.push(Retarget::Orphaned {
                    id: b.id,
                    from,
                    why,
                }),
            }
        }
        (specs, retargets)
    }
}

/// What a session's edits did to one breakpoint (D2c B11). `from` is the original member the
/// session redefined, or a commit's alias continues (B12).
#[derive(Debug, Clone, PartialEq)]
pub enum Retarget {
    /// It stops in member `to` in this session: the redefinition's code, or what the session
    /// runs for a committed member (B12). `per_hit`: its `when`, typed there, is typed at
    /// each hit (as [`Break::per_hit`] says for the stored code); false without a `when`.
    Moved {
        id: u32,
        from: (Hash, u32),
        to: (Hash, u32),
        per_hit: bool,
    },
    /// Its path (or `when`) does not work in the new code: it never stops in this session.
    Orphaned {
        id: u32,
        from: (Hash, u32),
        why: String,
    },
}

impl Retarget {
    /// The breakpoint's id.
    pub fn id(&self) -> u32 {
        match self {
            Retarget::Moved { id, .. } | Retarget::Orphaned { id, .. } => *id,
        }
    }

    /// The original member the session redefined.
    pub fn from(&self) -> (Hash, u32) {
        match self {
            Retarget::Moved { from, .. } | Retarget::Orphaned { from, .. } => *from,
        }
    }
}

/// `b`'s spec in member `to` of a session with edits `edits` (`Breaks::session_specs`), and
/// whether its `when` is typed per hit there, else why it is orphaned there.
fn retarget(
    cb: &Codebase,
    cx: &EvalContext,
    edits: &Edits,
    b: &Break,
    to: (Hash, u32),
) -> Result<(BreakSpec, bool), String> {
    let gone = |why: &str| format!("`{}` was redefined in this session: {why}", b.name);
    let map = edits.source_map(to).map_err(|why| gone(&why))?;
    // The path is spelt with the name the map uses: the redefined name, or the stored
    // member's (the breakpoint may have been set through another name of its member).
    let name = map.name();
    let path = format!("{name}{}", b.rest);
    let target = debug_break_in(map, to, name, &path).map_err(|ds| gone(first(&ds)))?;
    let per_hit = match &b.when {
        Some(w) => typing_at(cb, cx, edits.member_at(to), &target, w)
            .map_err(|ds| gone(&format!("its `when` no longer types there: {}", first(&ds))))?,
        None => false,
    };
    let spec = BreakSpec {
        id: b.id,
        member: to,
        at: target.at,
        node: target.node,
        when: b.when.clone(),
    };
    Ok((spec, per_hit))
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

    /// A session's edits over `expr`, as it starts them, with `name` redefined as `src`.
    fn redefined(cb: &Codebase, expr: &str, name: &str, src: &str) -> Edits {
        use alang_interp::debug::Maps;
        use alang_interp::{Budget, CapturedIo, Config, Expansions, Phase, prepare};
        use std::sync::Arc;
        let cx = cb.eval_context().unwrap();
        let (d, e) = alang_syntax::parse_eval(expr).unwrap();
        let e = cx.resolve_expr(&d, &e).unwrap();
        let def = cx.convert(&cx.check_expr(&e).unwrap()).unwrap();
        let config = Config::default();
        let prog = prepare(
            cb,
            &cx,
            &def,
            Phase::Eval,
            &config,
            &mut Budget::new(&config),
            &mut CapturedIo::default(),
            &mut Expansions::default(),
        )
        .unwrap();
        let maps = Maps::build(cb, &prog, Some((expr, &def)));
        let edits = Edits::new(Arc::new(prog), Arc::new(maps));
        let r = cb.debug_redefinition(&cx, name, src).unwrap();
        edits
            .redefine(cb, &cx, r, &config, &mut Expansions::default())
            .unwrap()
    }

    /// One chain (D2c B11): the breakpoint whose path the new code keeps moves there, with its
    /// `when` typed there; the one whose path it lacks is orphaned in the session; another
    /// definition's is unchanged.
    #[test]
    fn session_specs_move_one_and_orphan_another() {
        let cb = codebase("(def f (fn (x) (if (< x 0) 0 (+ x 1))))\n(def g (fn (y) (f y)))");
        let mut bs = Breaks::default();
        bs.add(&cb, "f/body/fn-body", Some("(> x 1)".into()))
            .unwrap();
        bs.add(&cb, "f/body/fn-body/else", None).unwrap();
        bs.add(&cb, "g", None).unwrap();
        let cx = cb.eval_context().unwrap();
        let old = cx.resolver().term("f").unwrap();
        let g = cx.resolver().term("g").unwrap();
        let edits = redefined(&cb, "(g 1)", "f", "(def f (fn (x) (let ((k 2)) (* x k))))");
        let to = edits.latest(old).expect("f is redirected");
        assert_ne!(to, old);
        // No edits: the specs are the registry's.
        let none = Edits::new(edits.base().clone(), edits.maps().clone());
        assert_eq!(bs.session_specs(&cb, &cx, &none), (bs.specs(), vec![]));
        let (specs, retargets) = bs.session_specs(&cb, &cx, &edits);
        let got: Vec<(u32, (Hash, u32))> = specs.iter().map(|s| (s.id, s.member)).collect();
        assert_eq!(got, [(1, to), (3, g)]);
        assert_eq!(specs[0].when.as_deref(), Some("(> x 1)"));
        assert_eq!(
            retargets[0],
            Retarget::Moved {
                id: 1,
                from: old,
                to,
                per_hit: false
            }
        );
        match &retargets[1] {
            Retarget::Orphaned { id: 2, from, why } => {
                assert_eq!(*from, old);
                assert!(why.contains("redefined in this session"), "{why}");
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(retargets.len(), 2);
        // The registry itself is untouched.
        assert_eq!(bs.specs().len(), 3);
    }

    /// A breakpoint on a member a commit bound (D2c B12) goes back to its original, which the
    /// session runs: it moves there when its path resolves there, and else stays as it is, as
    /// before the commit (its original was never redefined, so it is not orphaned).
    #[test]
    fn session_specs_follow_an_alias_or_keep_the_breakpoint() {
        let cb = codebase(
            "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))\n\
             (def h (fn (n) (* n 2)))\n(def k (fn (n) (if (< n 0) 0 (* n 3))))",
        );
        let mut bs = Breaks::default();
        bs.add(&cb, "k/body/fn-body/else", None).unwrap();
        bs.add(&cb, "k", None).unwrap();
        let cx = cb.eval_context().unwrap();
        let (h, k) = (
            cx.resolver().term("h").unwrap(),
            cx.resolver().term("k").unwrap(),
        );
        let edits = redefined(&cb, "(g 1)", "f", "(def f (fn (x) (* x 2)))");
        let (specs, retargets) = bs.session_specs(&cb, &cx, &edits.with_alias(k, h));
        let got: Vec<(u32, (Hash, u32))> = specs.iter().map(|s| (s.id, s.member)).collect();
        // `h` has no `else`: that breakpoint stays on `k`; the entry one moves to `h`.
        assert_eq!(got, [(1, k), (2, h)]);
        assert_eq!(
            retargets,
            [Retarget::Moved {
                id: 2,
                from: h,
                to: h,
                per_hit: false
            }]
        );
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
