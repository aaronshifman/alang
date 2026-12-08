//! Candidate fills for a hole (TH1 spec §2): locals, then functions applied to locals, each
//! tried in a throwaway copy of a small store holding only the hole's types.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use alang_syntax::{last_segment, namespace_of, segments, transitive, visible};

use super::{Candidate, CandidateHead, HoleSite};
use crate::builtins::{TASK_ROWS, heap_read_var};
use crate::core::LocalId;
use crate::effects::Labels;
use crate::env::Env;
use crate::infer::{Checker, Owner, TvRef, heap_safe};
use crate::suggest::edit_distance;
use crate::ty::{Link, Scheme, SkolemSlot, TvId, Tvs, Ty, ULabel, VarSlot};

/// At most this many fills per hole.
const MAX_CANDIDATES: usize = 5;
/// A function head is applied to at most this many locals.
const MAX_ARGS: usize = 3;
/// The work budget per hole, in units of work: one copy of the trial store, or one
/// unification. It keeps a hole in a big environment (std) fast; once spent, no more heads are
/// tried.
pub(crate) const MAX_TRIALS: usize = 4000;

#[cfg(test)]
thread_local! {
    /// The work each `candidates` call on this thread spent, for tests.
    pub(crate) static WORK: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

struct Scored {
    cand: Candidate,
    exact: bool,
    /// A local applied to locals: after the plain locals, before other heads.
    local_head: bool,
    /// A call that joins the definition's recursion (`needs_for`'s `div`): applied to the
    /// locals as they are, it may well recurse forever, so it comes after every fill that
    /// doesn't, exact ones included (`(go n)` in `go`'s own body is exact and loops).
    recursive: bool,
    distance: usize,
    text: String,
}

/// The hole's types, copied out of the checker's store into a small one of their own, so that
/// a trial copies only what it can touch (a whole batch's store is far bigger). Variables are
/// renumbered, and so are skolems (their names stay; the skolems that stand for let-quantified
/// variables are all named `_`, and are never printed).
///
/// Slots are copied as they are at report time, `pinned` (H37) included. The labels
/// `close_group` adds to pinned rows were added before the reports, so nothing is replayed.
struct Trials<'c, 'e> {
    ck: &'c Checker<'e>,
    base: Tvs,
    map: HashMap<TvId, Ty>,
    skolems: HashMap<u32, u32>,
    /// `task_call_labels`, once.
    task_call: Labels,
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
                // only the call row's tail, which was open when the thunk was checked but may
                // be closed by now; the call row also holds the built-in's own labels, which
                // the thunk's may share (`[exn async | e]`), so they are put back.
                let links: Vec<Link> = old.links.clone();
                if !links.is_empty() {
                    let links = links
                        .iter()
                        .map(|l| Link {
                            target: Ty::open_row(self.task_call, self.import(&l.target)),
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
        out = out.intersect(found);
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

/// The hole as the trials see it, in the small store: its type, the context row at each
/// occurrence, and the locals in scope at all of them. A fill goes in every occurrence of a
/// named hole, so it must fit each.
struct Want {
    ty: Ty,
    effs: Vec<Ty>,
    locals: Vec<(String, Scheme)>,
    /// The local names at any occurrence: a head of one of these names would mean the local.
    shadow: HashSet<String>,
    /// The `letrec`-bound locals whose group's values an occurrence is in (`HoleSite`).
    rec: HashSet<String>,
}

/// A function to try applied to locals.
struct Head<'a> {
    head: CandidateHead,
    /// Its scheme: a local's is already in the trial store; a global's is imported when tried.
    scheme: &'a Scheme,
    imported: bool,
    distance: usize,
}

/// Up to `MAX_CANDIDATES` fills for a hole, given its occurrences (`sites`, first first), best
/// first (TH1 spec §2): locals, then locals, globals and builtins applied to 1..=`MAX_ARGS`
/// locals. Every trial unifies in a copy of a store, thrown away. Bare global constants and
/// constructors are not candidates: only locals alone, and functions applied to locals, are.
pub(crate) fn candidates(ck: &Checker, sites: &[&HoleSite]) -> Vec<Candidate> {
    let site = sites[0];
    let mut tr = Trials {
        ck,
        base: Tvs::default(),
        map: HashMap::new(),
        skolems: HashMap::new(),
        task_call: task_call_labels(ck.env),
    };
    let common = |id: &LocalId| sites.iter().all(|s| s.local_ids.contains(id));
    let want = Want {
        ty: tr.import(&site.ty),
        effs: sites.iter().map(|s| tr.import(&s.eff)).collect(),
        locals: site
            .locals
            .iter()
            .zip(&site.local_ids)
            .filter(|(_, id)| common(id))
            .map(|((n, s), _)| (n.clone(), tr.scheme(s).into_owned()))
            .collect(),
        shadow: sites
            .iter()
            .flat_map(|s| s.locals.iter().map(|(n, _)| n.clone()))
            .collect(),
        rec: sites
            .iter()
            .flat_map(|s| s.rec_locals.iter().cloned())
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
    let mut search = Search {
        env: ck.env,
        want: &want,
        // Trial variables are deeper than every imported one, and are dropped with the copy.
        level: ck.level.max(ck.def_level) + 1,
        budget: MAX_TRIALS,
    };
    let mut out: Vec<Scored> = Vec::new();

    // Locals, alone.
    for (n, s) in &want.locals {
        if search.budget == 0 {
            break;
        }
        if !compatible(&tr.base, &s.ty, &want.ty) {
            continue;
        }
        search.budget -= 1;
        let mut tvs = tr.base.clone();
        let (t, _) = tvs.instantiate(s, search.level);
        if tvs.unify(ck.env, &want.ty, &t).is_ok() {
            let cand = Candidate {
                head: CandidateHead::Local(n.clone()),
                args: vec![],
            };
            out.push(scored(&tr.base, &tvs, &want.ty, cand, distance(n), false));
        }
    }

    // Functions applied to locals; the ones nearest the hole's name first, so that the budget
    // goes to them.
    let recursive = reaching(ck, &site.def);
    for h in collect_heads(ck, site, &want, &distance) {
        if search.budget == 0 {
            break;
        }
        let scheme = if h.imported {
            Cow::Borrowed(h.scheme)
        } else {
            tr.scheme(h.scheme)
        };
        let needs = needs_for(ck, &want, &h.head, &scheme, &recursive);
        let rec = joins_recursion(&want, &h.head, &recursive);
        // The fewest arguments that fit; a cheap look at the scheme skips most heads.
        for n in 1..=MAX_ARGS {
            let Some(res) = peel(&tr.base, &scheme.ty, n) else {
                break;
            };
            if !compatible(&tr.base, &res, &want.ty) || never_returns(&tr.base, &scheme.ty, n) {
                continue;
            }
            match search.apply(&tr.base, &scheme, &needs, n) {
                Some((tvs, args)) => {
                    let cand = Candidate {
                        head: h.head.clone(),
                        args,
                    };
                    out.push(scored(&tr.base, &tvs, &want.ty, cand, h.distance, rec));
                    break;
                }
                None if search.budget == 0 => break,
                None => {}
            }
        }
    }
    #[cfg(test)]
    WORK.with(|w| w.borrow_mut().push(MAX_TRIALS - search.budget));
    out.sort_by(|a, b| {
        let key = |s: &Scored| {
            (
                s.recursive,
                !s.exact,
                s.cand.args.len(),
                !s.local_head,
                s.distance,
            )
        };
        key(a).cmp(&key(b)).then_with(|| a.text.cmp(&b.text))
    });
    out.into_iter()
        .take(MAX_CANDIDATES)
        .map(|s| s.cand)
        .collect()
}

/// The functions to try at `site`, nearest the hole's name first: its locals, the batch's
/// definitions, the environment's globals and the builtins. Left out: the definition itself
/// while its type is inferred, names the code can't use, and names a local shadows (the fill's
/// text would mean the local).
fn collect_heads<'a>(
    ck: &'a Checker,
    site: &HoleSite,
    want: &'a Want,
    distance: &dyn Fn(&str) -> usize,
) -> Vec<Head<'a>> {
    let ns = namespace_of(&site.def);
    let shadowed = |n: &str| want.shadow.contains(n) || want.shadow.contains(last_segment(n));
    let mut heads: Vec<Head> = Vec::new();
    for (n, s) in &want.locals {
        heads.push(Head {
            head: CandidateHead::Local(n.clone()),
            scheme: s,
            imported: true,
            distance: distance(n),
        });
    }
    let global = |n: &String, s| Head {
        head: CandidateHead::Global(n.clone()),
        scheme: s,
        imported: false,
        distance: distance(n),
    };
    for (n, s) in &ck.batch {
        if !(site.def_inferred && *n == site.def) && usable(n, ns) && !shadowed(n) {
            heads.push(global(n, s));
        }
    }
    for (n, s) in &ck.env.globals {
        if !ck.batch.contains_key(n) && usable(n, ns) && !shadowed(n) {
            heads.push(global(n, s));
        }
    }
    for (n, s) in &ck.env.builtins {
        if !shadowed(n) {
            heads.push(Head {
                head: CandidateHead::Builtin(n.clone()),
                scheme: s,
                imported: false,
                distance: distance(n),
            });
        }
    }
    heads.sort_by(|a, b| (a.distance, head_name(&a.head)).cmp(&(b.distance, head_name(&b.head))));
    heads
}

/// What a head's use performs beyond its arrows' rows, as inference adds it.
struct Needs {
    /// Evaluating a global (A6), and `div` when calling it may recurse.
    labels: Labels,
    /// A heap read's element variable (`HEAP_READS`): reading a function has `div`.
    heap_read: Option<usize>,
}

/// What using `head` adds to the context: a global's evaluation labels; `div` for a call that
/// joins the definition's recursion (a batch definition reaching it, a `letrec`-bound local in its
/// group's values);
/// a heap read's element variable.
fn needs_for(
    ck: &Checker,
    want: &Want,
    head: &CandidateHead,
    scheme: &Scheme,
    recursive: &HashSet<&str>,
) -> Needs {
    let div = if joins_recursion(want, head, recursive) {
        Labels::DIV
    } else {
        Labels::EMPTY
    };
    match head {
        CandidateHead::Local(_) => Needs {
            labels: div,
            heap_read: None,
        },
        CandidateHead::Global(n) => Needs {
            labels: eval_labels(ck, n).union(div),
            heap_read: None,
        },
        CandidateHead::Builtin(n) => Needs {
            labels: Labels::EMPTY,
            heap_read: heap_read_var(n, scheme),
        },
    }
}

/// Whether a call of `head` joins the definition's recursion: a batch definition reaching it
/// (`reaching`, the definition itself included), or a `letrec`-bound local in its group's values.
fn joins_recursion(want: &Want, head: &CandidateHead, recursive: &HashSet<&str>) -> bool {
    match head {
        CandidateHead::Local(n) => want.rec.contains(n),
        CandidateHead::Global(n) => recursive.contains(n.as_str()),
        CandidateHead::Builtin(_) => false,
    }
}

/// The labels evaluating the global `name` has (`Checker::global_effects`).
fn eval_labels(ck: &Checker, name: &str) -> Labels {
    // A member of a group still open when the hole was met has no known labels; the reports
    // come after every group is closed, so its evaluation row holds them by now.
    ck.known_eval_labels(name)
        .unwrap_or_else(|| match ck.eval_rows.get(name) {
            Some(row) => ck.tvs.row_parts(row).0,
            None => Labels::EMPTY,
        })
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

/// What every trial of one hole shares, and the budget they spend.
struct Search<'a> {
    env: &'a Env,
    want: &'a Want,
    level: u32,
    budget: usize,
}

impl Search<'_> {
    /// `scheme` applied to `n` locals with a result of the hole's type, in a copy of `base`:
    /// the copy and the locals' names. Each applied arrow's row must fit the hole's context
    /// row, since the call performs it, and so must what `needs` says the use adds.
    ///
    /// A heap read's `div` is decided here, eagerly and conservatively: the checker waits
    /// until the element type is settled (`decide_heap_reads`), but a trial has nothing to wait
    /// for, so an element still a variable counts as maybe a function.
    fn apply(
        &mut self,
        base: &Tvs,
        scheme: &Scheme,
        needs: &Needs,
        n: usize,
    ) -> Option<(Tvs, Vec<String>)> {
        let level = self.level;
        self.spend()?;
        let mut tvs = base.clone();
        let (t, inst) = tvs.instantiate(scheme, level);
        if !needs.labels.is_empty() {
            let row = Ty::open_row(needs.labels, tvs.fresh_row(level));
            self.fits(&mut tvs, &row)?;
        }
        self.args(tvs, t, n, &inst, needs)
    }

    /// `t` applied to `n` more locals, each tried in turn (innermost first), backtracking when
    /// a later step fails: `(go n)` when `go` itself would fit the first argument.
    fn args(
        &mut self,
        mut tvs: Tvs,
        t: Ty,
        n: usize,
        inst: &[Ty],
        needs: &Needs,
    ) -> Option<(Tvs, Vec<String>)> {
        let (env, want, level) = (self.env, self.want, self.level);
        if n == 0 {
            self.spend()?;
            tvs.unify(env, &want.ty, &t).ok()?;
            if let Some(i) = needs.heap_read
                && !heap_safe(env, &tvs, &inst[i])
            {
                let row = Ty::open_row(Labels::DIV, tvs.fresh_row(level));
                self.fits(&mut tvs, &row)?;
            }
            return Some((tvs, Vec::new()));
        }
        let Ty::Fun(a, row, r) = tvs.resolve(&t) else {
            return None;
        };
        self.spend()?;
        self.fits(&mut tvs, &row)?;
        for (ln, ls) in &want.locals {
            if !compatible(&tvs, &ls.ty, &a) {
                continue;
            }
            self.spend()?;
            let mut trial = tvs.clone();
            let (lt, _) = trial.instantiate(ls, level);
            if trial.unify(env, &a, &lt).is_err() {
                continue;
            }
            if let Some((done, mut rest)) = self.args(trial, (*r).clone(), n - 1, inst, needs) {
                rest.insert(0, ln.clone());
                return Some((done, rest));
            }
            if self.budget == 0 {
                return None;
            }
        }
        None
    }

    /// Requires `row` (performed at the hole) to fit the context at every occurrence: the
    /// first takes `row` itself, the others its labels, each with a tail of its own.
    fn fits(&mut self, tvs: &mut Tvs, row: &Ty) -> Option<()> {
        let (env, want, level) = (self.env, self.want, self.level);
        let (first, others) = want.effs.split_first()?;
        // The labels `row` performs, before unifying binds its tail to the context's rest.
        let (labels, user, _) = tvs.row_parts(row);
        tvs.unify(env, first, row).ok()?;
        for eff in others {
            let copy = Ty::open_row_with(labels, user.clone(), tvs.fresh_row(level));
            tvs.unify(env, eff, &copy).ok()?;
        }
        Some(())
    }

    /// One unit of work, if the budget has it.
    fn spend(&mut self) -> Option<()> {
        self.budget = self.budget.checked_sub(1)?;
        Some(())
    }
}

fn head_name(h: &CandidateHead) -> &str {
    match h {
        CandidateHead::Local(n) | CandidateHead::Global(n) | CandidateHead::Builtin(n) => n,
    }
}

fn scored(
    base: &Tvs,
    after: &Tvs,
    want: &Ty,
    cand: Candidate,
    distance: usize,
    recursive: bool,
) -> Scored {
    let name = head_name(&cand.head);
    let text = if cand.args.is_empty() {
        name.to_string()
    } else {
        format!("({name} {})", cand.args.join(" "))
    };
    let fresh = base.vars.len() as u32;
    Scored {
        exact: renamed(&after.zonk(want), want, fresh, &mut HashMap::new()),
        local_head: matches!(cand.head, CandidateHead::Local(_)) && !cand.args.is_empty(),
        recursive,
        distance,
        text,
        cand,
    }
}

/// Whether `got` is `want` with some of its variables renamed, one to one, to variables made
/// by the trial (numbered from `fresh`). Only the hole's type is compared: a fill is exact when
/// the trial narrows none of the variables in it (to a type, or to another variable of the
/// definition). Variables that are only in the locals' types or the context rows are not
/// looked at, so a fill that narrows a local's type (and so the definition's) still counts as
/// exact.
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

/// Whether code in namespace `ns` may name the global `name`, by the store resolver's rules
/// (`alang_syntax::names`): not an old version (`Name#hash`), not another namespace's
/// `internal` name, and not a library's own dependency (`lib.a.lib.…`) unless the code is in
/// that library. The environment holds them all.
fn usable(name: &str, ns: &str) -> bool {
    if name.contains('#') || !visible(name, ns) {
        return false;
    }
    if transitive(name) {
        let lib = segments(name)[..2].join(".");
        return ns == lib || ns.starts_with(&format!("{lib}."));
    }
    true
}

#[cfg(test)]
mod tests {
    use alang_syntax::parse_program;

    use super::{MAX_TRIALS, WORK};
    use crate::{Env, Scheme, Ty, check_program};

    /// The budget holds: no hole spends more than `MAX_TRIALS` units of work, even in an
    /// environment that keeps every trial busy.
    #[test]
    fn the_work_per_hole_is_bounded() {
        let mut env = Env::new();
        for i in 0..2000 {
            env.globals.insert(
                format!("m{}.f{i}", i % 40),
                Scheme::mono(Ty::fun(Ty::int(), Ty::int())),
            );
        }
        let forms =
            parse_program("(def f : (-> Int String Int) (fn (n s) (+ ?a (+ ?b ?))))").unwrap();
        WORK.with(|w| w.borrow_mut().clear());
        check_program(&env, &forms).unwrap();
        let work = WORK.with(|w| w.borrow().clone());
        assert_eq!(work.len(), 3);
        assert!(work.iter().all(|w| *w <= MAX_TRIALS), "{work:?}");
        // The environment is big enough to spend it.
        assert!(work.iter().any(|w| *w + 10 >= MAX_TRIALS), "{work:?}");
    }
}
