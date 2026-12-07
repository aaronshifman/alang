//! Typed holes (TH1): what the checker records at each hole, and the report built from it once
//! the definition's types are final.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use alang_syntax::{AstPath, last_segment, namespace_of, segments};

use crate::builtins::{HEAP_READS, TASK_ROWS};
use crate::effects::Labels;
use crate::env::Env;
use crate::infer::{Checker, Owner, TvRef, heap_safe};
use crate::print::{Namer, type_text};
use crate::suggest::edit_distance;
use crate::ty::{Link, Scheme, SkolemSlot, TvId, Tvs, Ty, ULabel, VarSlot};

/// One hole occurrence, as the checker met it.
#[derive(Debug)]
pub(crate) struct HoleSite {
    pub def: String,
    /// `def` has no annotation: its type was being inferred at the hole, so it is no fill.
    pub def_inferred: bool,
    pub name: Option<String>,
    pub index: u32,
    pub path: AstPath,
    pub ty: Ty,
    /// The context row at the hole: what code there may do.
    pub eff: Ty,
    /// The locals in scope at this stage, innermost first, one per name, with their schemes as
    /// they were at the hole.
    pub locals: Vec<(String, Scheme)>,
}

/// What a hole needs (TH1 spec §2), one per hole (a named hole's occurrences share one).
#[derive(Debug, Clone, PartialEq)]
pub struct HoleReport {
    pub name: Option<String>,
    /// Its number: the first occurrence's.
    pub index: u32,
    /// Every occurrence's path, in number order.
    pub paths: Vec<String>,
    /// The expected type, printed; variables free at the end are named like a scheme's.
    pub expected: String,
    /// The effect row available at the (first) hole, printed.
    pub effects: String,
    /// Locals in scope at the first occurrence, innermost first: (name, printed type).
    pub locals: Vec<(String, String)>,
    /// Up to 5 fills, best first (Task 3).
    pub candidates: Vec<Candidate>,
}

/// A fill that type-checks at the hole: `head` alone, or `head` applied to locals.
#[derive(Debug, Clone, PartialEq)]
pub struct Candidate {
    pub head: CandidateHead,
    pub args: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CandidateHead {
    Local(String),
    /// A global, by its full name (the store shortens it for display).
    Global(String),
    Builtin(String),
}

impl HoleReport {
    /// `?acc` or `?3`.
    pub fn label(&self) -> String {
        label(self.name.as_deref(), self.index)
    }
}

impl HoleSite {
    /// `?acc` or `?3`.
    pub fn label(&self) -> String {
        label(self.name.as_deref(), self.index)
    }
}

fn label(name: Option<&str>, index: u32) -> String {
    match name {
        Some(n) => format!("?{n}"),
        None => format!("?{index}"),
    }
}

/// The reports for `def`'s holes, from the checker's live types (before they are finalized
/// away).
pub(crate) fn reports(ck: &Checker, def: &str) -> Vec<HoleReport> {
    let mut by_hole: Vec<(Option<String>, Vec<&HoleSite>)> = Vec::new();
    let mut named: HashMap<&str, usize> = HashMap::new();
    for s in ck.holes.iter().filter(|s| s.def == def) {
        match &s.name {
            Some(n) => match named.get(n.as_str()) {
                Some(&i) => by_hole[i].1.push(s),
                None => {
                    named.insert(n, by_hole.len());
                    by_hole.push((Some(n.clone()), vec![s]));
                }
            },
            None => by_hole.push((None, vec![s])),
        }
    }
    let mut out: Vec<HoleReport> = by_hole
        .into_iter()
        .map(|(name, mut sites)| {
            sites.sort_by_key(|s| s.index);
            let first = sites[0];
            // One namer per hole, so the locals, the expected type and the effects share names.
            // The locals are named first, so `(fn (x) ?)` reads `x : a`, hole `b`.
            let mut namer = Namer::new();
            // The user's skolems keep their names: claim them before any variable is named.
            let schemes = first.locals.iter().map(|(_, s)| &s.ty);
            let tys: Vec<&Ty> = schemes.chain([&first.ty, &first.eff]).collect();
            ck.tvs.claim_skolems(&tys, &mut namer);
            let locals = first
                .locals
                .iter()
                .map(|(n, s)| {
                    // A generalized local prints with its `forall`.
                    (n.clone(), type_text(&ck.tvs.scheme_surface(s, &mut namer)))
                })
                .collect();
            let expected = type_text(&ck.tvs.to_surface(&first.ty, &mut namer));
            let effects = ck.tvs.row_text(&first.eff, &mut namer);
            HoleReport {
                name,
                index: first.index,
                paths: sites.iter().map(|s| s.path.to_string()).collect(),
                expected,
                effects,
                locals,
                candidates: candidates(ck, first),
            }
        })
        .collect();
    out.sort_by_key(|r| r.index);
    out
}

/// At most this many fills per hole.
const MAX_CANDIDATES: usize = 5;
/// A function head is applied to at most this many locals.
const MAX_ARGS: usize = 3;
/// The work budget per hole, in trials (a copy of the store and a unification). It keeps a
/// hole in a big environment (std) fast; once spent, no more heads are tried.
const MAX_TRIALS: usize = 4000;

struct Scored {
    cand: Candidate,
    exact: bool,
    distance: usize,
    text: String,
}

/// The hole's types, copied out of the checker's store into a small one of their own, so that
/// a trial copies only what it can touch (a whole batch's store is far bigger). Variables are
/// renumbered, and so are skolems (their names stay).
struct Trials<'c, 'e> {
    ck: &'c Checker<'e>,
    base: Tvs,
    map: HashMap<TvId, Ty>,
    skolems: HashMap<u32, u32>,
}

impl Trials<'_, '_> {
    /// `t` (which may be a scheme's type) in the small store.
    fn import(&mut self, t: &Ty) -> Ty {
        let z = self.ck.tvs.zonk(t);
        self.rename(&z)
    }

    fn rename(&mut self, t: &Ty) -> Ty {
        match t {
            Ty::Var(v) => {
                if let Some(t) = self.map.get(v) {
                    return t.clone();
                }
                let old = &self.ck.tvs.vars[v.0 as usize];
                // A variable an enclosing `let` or `letrec` quantified after the hole was met
                // (the hole is in the bound value: a parameter's type, a latent row) is free in
                // the store but stands for any type: every use instantiates the binding's
                // scheme. A fill may not narrow it, so it comes in rigid. The checker's own
                // record of what each binding quantified (`owners`, `row_owners`) says which;
                // the definition's top-level quantifiers (`Owner::Global`) stay flexible, as
                // the fill decides the definition's type. Known limitation: a hole in a let- or
                // letrec-bound lambda gets no fill that adds effects, as its row was generalized
                // (`(let ((t (fn () ?println))) (t))` offers no `println`).
                let key = TvRef::Var(*v);
                let local = |m: &HashMap<TvRef, Vec<(Owner, u32)>>| {
                    m.get(&key)
                        .is_some_and(|os| os.iter().any(|(o, _)| matches!(o, Owner::Local(_))))
                };
                if local(&self.ck.owners) || local(&self.ck.row_owners) {
                    let n = self.base.skolems.len() as u32;
                    self.base.skolems.push(SkolemSlot {
                        first_order: old.first_order,
                        sendable: old.sendable.clone(),
                        flaggable: false,
                        level: old.level,
                        binding: None,
                        row: old.row,
                        task_row: old.task_row.clone(),
                    });
                    let t = Ty::Skolem(n, "_".to_string());
                    self.map.insert(*v, t.clone());
                    return t;
                }
                let n = TvId(self.base.vars.len() as u32);
                self.base.vars.push(VarSlot {
                    binding: None,
                    links: Vec::new(),
                    ..old.clone()
                });
                self.map.insert(*v, Ty::Var(n));
                // A task row's links (H23): what the thunk does must fit the starting call's
                // row, so a trial adding to the thunk's row is held to it. A link's target is
                // only the call row's tail, which was open when the thunk was checked but is
                // closed by now; the call row also holds the built-in's own labels, which the
                // thunk's may share (`[exn async | e]`), so they are put back.
                let links: Vec<Link> = old.links.clone();
                if !links.is_empty() {
                    let fixed = task_call_labels(self.ck.env);
                    let links = links
                        .iter()
                        .map(|l| Link {
                            target: Ty::open_row(fixed, self.import(&l.target)),
                            at: l.at.clone(),
                        })
                        .collect();
                    self.base.vars[n.0 as usize].links = links;
                    self.base.linked.push(n);
                }
                Ty::Var(n)
            }
            Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| self.rename(x)).collect()),
            Ty::Fun(a, e, r) => Ty::arrow(self.rename(a), self.rename(e), self.rename(r)),
            Ty::Row(l, u, tail) => Ty::Row(
                *l,
                u.iter()
                    .map(|x| ULabel {
                        name: x.name.clone(),
                        args: x.args.iter().map(|a| self.rename(a)).collect(),
                    })
                    .collect(),
                tail.as_ref().map(|x| Box::new(self.rename(x))),
            ),
            Ty::Skolem(id, name) => {
                let n = match self.skolems.get(id) {
                    Some(n) => *n,
                    None => {
                        let n = self.base.skolems.len() as u32;
                        let old = &self.ck.tvs.skolems[*id as usize];
                        // Zonking applied any local equation.
                        self.base.skolems.push(SkolemSlot {
                            binding: None,
                            ..old.clone()
                        });
                        self.skolems.insert(*id, n);
                        n
                    }
                };
                Ty::Skolem(n, name.clone())
            }
            Ty::Gen(_) | Ty::RowGen(_) => t.clone(),
        }
    }

    /// `s` in the small store: a global's scheme is closed, so only a scheme that mentions the
    /// checker's store (a batch scheme with variables left) is copied.
    fn scheme<'s>(&mut self, s: &'s Scheme) -> Cow<'s, Scheme> {
        if in_store(&s.ty) {
            Cow::Owned(Scheme {
                ty: self.import(&s.ty),
                ..s.clone()
            })
        } else {
            Cow::Borrowed(s)
        }
    }
}

/// The labels every `TASK_ROWS` built-in's call row holds besides its task row's tail (the
/// `exn async` of `[exn async | e]`): what a thunk may do that its link's target need not hold.
/// Read from the schemes, keeping only labels all of them share.
fn task_call_labels(env: &Env) -> Labels {
    let mut out = Labels::ALL;
    for (name, _) in TASK_ROWS {
        let Some(s) = env.builtins.get(*name) else {
            return Labels::EMPTY;
        };
        let mut found = Labels::EMPTY;
        let mut cur = &s.ty;
        while let Ty::Fun(_, e, r) = cur {
            if let Ty::Row(l, _, Some(tail)) = &**e
                && matches!(**tail, Ty::RowGen(j) if s.task_rows.contains(&j))
            {
                found = *l;
            }
            cur = r;
        }
        out = out.minus(out.minus(found));
    }
    out
}

/// Whether `t` mentions a variable or skolem of a store.
fn in_store(t: &Ty) -> bool {
    match t {
        Ty::Var(_) | Ty::Skolem(..) => true,
        Ty::Con(_, xs) => xs.iter().any(in_store),
        Ty::Fun(a, e, r) => in_store(a) || in_store(e) || in_store(r),
        Ty::Row(_, u, tail) => {
            u.iter().any(|x| x.args.iter().any(in_store)) || tail.as_deref().is_some_and(in_store)
        }
        Ty::Gen(_) | Ty::RowGen(_) => false,
    }
}

/// The hole as the trials see it: its type, its context row and its locals, in the small store.
struct Want {
    ty: Ty,
    eff: Ty,
    locals: Vec<(String, Scheme)>,
}

/// Up to 5 fills for `site`, best first (TH1 spec §2): locals, then globals and builtins
/// applied to 1..=3 locals. Every trial unifies in a copy of a store, thrown away.
pub(crate) fn candidates(ck: &Checker, site: &HoleSite) -> Vec<Candidate> {
    let env = ck.env;
    let mut tr = Trials {
        ck,
        base: Tvs::default(),
        map: HashMap::new(),
        skolems: HashMap::new(),
    };
    let want = Want {
        ty: tr.import(&site.ty),
        eff: tr.import(&site.eff),
        locals: site
            .locals
            .iter()
            .map(|(n, s)| (n.clone(), tr.scheme(s).into_owned()))
            .collect(),
    };
    let hole_name = site.name.as_deref().unwrap_or("");
    let distance = |n: &str| {
        if hole_name.is_empty() {
            0
        } else {
            edit_distance(last_segment(n), hole_name)
        }
    };
    // Trial variables are deeper than every imported one, and are dropped with the copy.
    let level = ck.level.max(ck.def_level) + 1;
    let mut budget = MAX_TRIALS;
    let mut out: Vec<Scored> = Vec::new();

    // Locals, alone.
    for (n, s) in &want.locals {
        if budget == 0 {
            break;
        }
        if !compatible(&tr.base, &s.ty, &want.ty) {
            continue;
        }
        budget -= 1;
        let mut tvs = tr.base.clone();
        let (t, _) = tvs.instantiate(s, level);
        if tvs.unify(env, &want.ty, &t).is_ok() {
            let cand = Candidate {
                head: CandidateHead::Local(n.clone()),
                args: vec![],
            };
            out.push(scored(&tr.base, &tvs, &want.ty, cand, distance(n)));
        }
    }

    // Globals (the batch's, then the environment's) and builtins, applied to locals; the ones
    // nearest the hole's name first, so that the budget goes to them.
    let ns = namespace_of(&site.def);
    // A local of the same name would be what the fill's text means.
    let shadowed = |n: &str| {
        site.locals
            .iter()
            .any(|(l, _)| l == n || l == last_segment(n))
    };
    let recursive = reaching(ck, &site.def);
    let mut heads: Vec<(usize, CandidateHead, &Scheme)> = Vec::new();
    for (n, s) in &ck.batch {
        if !(site.def_inferred && *n == site.def) && usable(n, ns) && !shadowed(n) {
            heads.push((distance(n), CandidateHead::Global(n.clone()), s));
        }
    }
    for (n, s) in &env.globals {
        if !ck.batch.contains_key(n) && usable(n, ns) && !shadowed(n) {
            heads.push((distance(n), CandidateHead::Global(n.clone()), s));
        }
    }
    for (n, s) in &env.builtins {
        if !shadowed(n) {
            heads.push((distance(n), CandidateHead::Builtin(n.clone()), s));
        }
    }
    heads.sort_by(|a, b| (a.0, head_name(&a.1)).cmp(&(b.0, head_name(&b.1))));
    for (dist, head, scheme) in heads {
        if budget == 0 {
            break;
        }
        let scheme = tr.scheme(scheme);
        let needs = Needs {
            labels: match &head {
                CandidateHead::Global(n) if recursive.contains(n.as_str()) => {
                    eval_labels(ck, n).union(Labels::DIV)
                }
                CandidateHead::Global(n) => eval_labels(ck, n),
                _ => Labels::EMPTY,
            },
            heap_read: match &head {
                CandidateHead::Builtin(n) => HEAP_READS
                    .iter()
                    .find(|(b, _)| b == n)
                    .and_then(|(_, v)| scheme.vars.iter().position(|x| x.name == *v)),
                _ => None,
            },
        };
        // The fewest arguments that fit; a cheap look at the scheme skips most heads.
        for n in 1..=MAX_ARGS {
            let Some(res) = peel(&tr.base, &scheme.ty, n) else {
                break;
            };
            if !compatible(&tr.base, &res, &want.ty) || never_returns(&tr.base, &scheme.ty, n) {
                continue;
            }
            match apply(env, &tr.base, &want, &scheme, &needs, n, level, &mut budget) {
                Some((tvs, args)) => {
                    let cand = Candidate {
                        head: head.clone(),
                        args,
                    };
                    out.push(scored(&tr.base, &tvs, &want.ty, cand, dist));
                    break;
                }
                None if budget == 0 => break,
                None => {}
            }
        }
    }
    out.sort_by(|a, b| {
        (!a.exact, a.cand.args.len(), a.distance, &a.text).cmp(&(
            !b.exact,
            b.cand.args.len(),
            b.distance,
            &b.text,
        ))
    });
    out.into_iter()
        .take(MAX_CANDIDATES)
        .map(|s| s.cand)
        .collect()
}

/// What a head's use performs beyond its arrows' rows, as inference adds it.
struct Needs {
    /// Evaluating the global (A6), and `div` when calling it joins the definition's recursion.
    labels: Labels,
    /// A heap read's element variable (`HEAP_READS`): reading a function has `div`.
    heap_read: Option<usize>,
}

/// The labels evaluating the global `name` has (`Checker::global_effects`).
fn eval_labels(ck: &Checker, name: &str) -> Labels {
    if let Some(l) = ck
        .effects_done
        .get(name)
        .or_else(|| ck.env.effects.get(name))
    {
        return *l;
    }
    match ck.eval_rows.get(name) {
        Some(row) => ck.tvs.row_parts(row).0,
        None => Labels::EMPTY,
    }
}

/// The batch definitions that refer to `def`, directly or through others, and `def` itself: a
/// fill calling one makes `def` recursive. Whether the recursion is structural is not
/// looked at; it is taken to have `div`.
fn reaching<'c>(ck: &'c Checker, def: &'c str) -> HashSet<&'c str> {
    let mut out: HashSet<&str> = HashSet::from([def]);
    let mut todo = vec![def];
    while let Some(d) = todo.pop() {
        for (from, to) in &ck.batch_refs {
            if to.contains(d) && out.insert(from.as_str()) {
                todo.push(from.as_str());
            }
        }
    }
    out
}

/// `scheme` applied to `n` locals with a result of the hole's type, in a copy of `base`: the
/// copy and the locals' names. Each applied arrow's row must fit the hole's context row, since
/// the call performs it, and so must what `needs` says the use adds.
#[allow(clippy::too_many_arguments)]
fn apply(
    env: &Env,
    base: &Tvs,
    want: &Want,
    scheme: &Scheme,
    needs: &Needs,
    n: usize,
    level: u32,
    budget: &mut usize,
) -> Option<(Tvs, Vec<String>)> {
    *budget = budget.checked_sub(1)?;
    let mut tvs = base.clone();
    let (mut t, inst) = tvs.instantiate(scheme, level);
    if !needs.labels.is_empty() {
        let row = Ty::open_row(needs.labels, tvs.fresh_row(level));
        tvs.unify(env, &want.eff, &row).ok()?;
    }
    let mut args = Vec::new();
    for _ in 0..n {
        let Ty::Fun(a, row, r) = tvs.resolve(&t) else {
            return None;
        };
        *budget = budget.checked_sub(1)?;
        tvs.unify(env, &want.eff, &row).ok()?;
        let mut found = None;
        for (ln, ls) in &want.locals {
            if !compatible(&tvs, &ls.ty, &a) {
                continue;
            }
            *budget = budget.checked_sub(1)?;
            let mut trial = tvs.clone();
            let (lt, _) = trial.instantiate(ls, level);
            if trial.unify(env, &a, &lt).is_ok() {
                found = Some((ln.clone(), trial));
                break;
            }
        }
        let (ln, trial) = found?;
        args.push(ln);
        tvs = trial;
        t = *r;
    }
    *budget = budget.checked_sub(1)?;
    tvs.unify(env, &want.ty, &t).ok()?;
    if let Some(i) = needs.heap_read
        && !heap_safe(env, &tvs, &inst[i])
    {
        let row = Ty::open_row(Labels::DIV, tvs.fresh_row(level));
        tvs.unify(env, &want.eff, &row).ok()?;
    }
    Some((tvs, args))
}

fn head_name(h: &CandidateHead) -> &str {
    match h {
        CandidateHead::Local(n) | CandidateHead::Global(n) | CandidateHead::Builtin(n) => n,
    }
}

fn scored(base: &Tvs, after: &Tvs, want: &Ty, cand: Candidate, distance: usize) -> Scored {
    let name = head_name(&cand.head);
    let text = if cand.args.is_empty() {
        name.to_string()
    } else {
        format!("({name} {})", cand.args.join(" "))
    };
    let fresh = base.vars.len() as u32;
    Scored {
        exact: renamed(&after.zonk(want), want, fresh, &mut HashMap::new()),
        distance,
        text,
        cand,
    }
}

/// Whether `got` is `want` with some of its variables renamed, one to one, to variables made
/// by the trial (numbered from `fresh`): the fill takes the hole's type as it is, narrowing
/// none of its variables (to a type, or to another variable of the definition).
fn renamed(got: &Ty, want: &Ty, fresh: u32, map: &mut HashMap<TvId, TvId>) -> bool {
    match (got, want) {
        (Ty::Var(g), Ty::Var(w)) if g == w => true,
        (Ty::Var(g), Ty::Var(w)) if g.0 >= fresh => {
            *map.entry(*g).or_insert(*w) == *w && map.iter().all(|(k, v)| k == g || v != w)
        }
        (Ty::Con(n, xs), Ty::Con(m, ys)) => {
            n == m
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| renamed(x, y, fresh, map))
        }
        (Ty::Fun(a1, e1, r1), Ty::Fun(a2, e2, r2)) => {
            renamed(a1, a2, fresh, map)
                && renamed(e1, e2, fresh, map)
                && renamed(r1, r2, fresh, map)
        }
        (Ty::Row(l1, u1, t1), Ty::Row(l2, u2, t2)) => {
            l1 == l2
                && u1.len() == u2.len()
                && u1.iter().zip(u2).all(|(x, y)| {
                    x.name == y.name
                        && x.args.len() == y.args.len()
                        && x.args
                            .iter()
                            .zip(&y.args)
                            .all(|(p, q)| renamed(p, q, fresh, map))
                })
                && match (t1, t2) {
                    (Some(x), Some(y)) => renamed(x, y, fresh, map),
                    (None, None) => true,
                    _ => false,
                }
        }
        _ => got == want,
    }
}

/// The result of `t` (a scheme's type) after `n` arrows, if it has that many.
fn peel(tvs: &Tvs, t: &Ty, n: usize) -> Option<Ty> {
    let mut cur = tvs.resolve(t);
    for _ in 0..n {
        let Ty::Fun(_, _, r) = cur else {
            return None;
        };
        cur = tvs.resolve(&r);
    }
    Some(cur)
}

/// Whether `t` (a scheme's type) applied to `n` arguments has a quantified variable for its
/// result that is in none of the arguments or rows: by parametricity the call never returns
/// (`panic`, `exit`), so it "fits" any hole without being an answer. `await`'s `a` is in its
/// argument, so it stays.
fn never_returns(tvs: &Tvs, t: &Ty, n: usize) -> bool {
    let mut parts = Vec::new();
    let mut cur = tvs.resolve(t);
    for _ in 0..n {
        let Ty::Fun(a, e, r) = cur else {
            return false;
        };
        parts.push(*a);
        parts.push(*e);
        cur = tvs.resolve(&r);
    }
    match cur {
        Ty::Gen(i) => !parts.iter().any(|p| mentions_gen(tvs, p, i)),
        _ => false,
    }
}

fn mentions_gen(tvs: &Tvs, t: &Ty, i: u32) -> bool {
    match &*tvs.head(t) {
        Ty::Gen(j) => *j == i,
        Ty::Con(_, xs) => xs.iter().any(|x| mentions_gen(tvs, x, i)),
        Ty::Fun(a, e, r) => {
            mentions_gen(tvs, a, i) || mentions_gen(tvs, e, i) || mentions_gen(tvs, r, i)
        }
        Ty::Row(_, u, _) => u
            .iter()
            .any(|x| x.args.iter().any(|y| mentions_gen(tvs, y, i))),
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => false,
    }
}

/// A cheap look at the outermost constructors of `a` and `b` (either may be a scheme's type):
/// false when they can never unify, so the trial is skipped.
fn compatible(tvs: &Tvs, a: &Ty, b: &Ty) -> bool {
    match (&*tvs.head(a), &*tvs.head(b)) {
        (Ty::Var(_) | Ty::Gen(_), _) | (_, Ty::Var(_) | Ty::Gen(_)) => true,
        (Ty::Con(n, xs), Ty::Con(m, ys)) => n == m && xs.len() == ys.len(),
        (Ty::Fun(..), Ty::Fun(..)) => true,
        (Ty::Skolem(i, _), Ty::Skolem(j, _)) => i == j,
        _ => false,
    }
}

/// Whether code in namespace `ns` may name the global `name`: not an old version
/// (`Name#hash`), another namespace's `internal` name, or a library's own dependency. The
/// environment holds them all; this mirrors the store's resolver.
fn usable(name: &str, ns: &str) -> bool {
    if name.contains('#') {
        return false;
    }
    let under =
        |owner: &str| owner.is_empty() || ns == owner || ns.starts_with(&format!("{owner}."));
    let s = segments(name);
    if s.len() >= 4 && s[0] == "lib" && s[2] == "lib" && !under(&s[..2].join(".")) {
        return false;
    }
    match s[..s.len() - 1].iter().position(|x| *x == "internal") {
        Some(i) => under(&s[..i].join(".")),
        None => true,
    }
}
