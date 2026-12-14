//! A debug session's edits (D2c A15): its redefinitions lowered on top of the program it
//! started with, and that program relinked so new calls of a redefined member run its latest
//! code. Nothing is looked up at run time: until a session redefines a member as anything but
//! its stored code, it runs its start program itself; after that, a copy whose call sites name
//! the latest code (B5).

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use alang_lower::{Block, Fun, FunId, Global, GlobalId, Lowered, Op, Program, Source, Stmt, Term};
use alang_store::{
    Codebase, EvalContext, HCore, HData, HDef, Hash, ProbeAt, Redefinition, SourceMap, TermRef,
};
use alang_syntax::Diagnostic;

use super::maps::Maps;
use crate::budget::{Budget, Config};
use crate::expand::{Expansions, prepare_extension_in};
use crate::machine::CapturedIo;

type Key = (Hash, u32);

/// The store, plus a session's redefinitions, which are not in it (D2c B4): what lowering a
/// redefinition collects from. A redefinition's group is named as the member it redefines.
pub(crate) struct Overlay<'a> {
    cb: &'a Codebase,
    /// Each redefinition's group hash → the redefined name and the group.
    groups: &'a HashMap<Hash, (String, Vec<HDef>)>,
}

impl Source for Overlay<'_> {
    fn term_group(&self, hash: &Hash) -> Result<Vec<HDef>, Diagnostic> {
        match self.groups.get(hash) {
            Some((_, g)) => Ok(g.clone()),
            None => Source::term_group(self.cb, hash),
        }
    }

    fn data_group(&self, hash: &Hash) -> Result<Vec<HData>, Diagnostic> {
        Source::data_group(self.cb, hash)
    }

    fn term_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        match self.groups.get(hash) {
            Some((name, _)) => Ok(name.clone()),
            None => Source::term_name(self.cb, hash, idx),
        }
    }

    fn data_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        Source::data_name(self.cb, hash, idx)
    }

    fn effect(&self, hash: &Hash) -> Result<(String, Vec<(String, u32)>), Diagnostic> {
        Source::effect(self.cb, hash)
    }

    fn term_member(&self, name: &str) -> Result<Option<(Hash, u32)>, Diagnostic> {
        Source::term_member(self.cb, name)
    }

    fn canonical_member(
        &self,
        name: &str,
        data: (Hash, u32),
    ) -> Result<Option<(Hash, u32)>, Diagnostic> {
        Source::canonical_member(self.cb, name, data)
    }
}

/// Sends the calls of the member `from` to `to` (B5).
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Route {
    /// The member whose calls move: what it was lowered to is `members[from]` in the program
    /// being linked (none when that program never lowered it).
    pub from: Key,
    /// Called as `from` is (`compatible`): the latest version itself, or a stand-in for it
    /// that `routes` appended to the program being linked.
    pub to: Lowered,
}

/// `pristine` with the calls of each route's member sent to its target (B5):
/// - a function to one of the same arity: every `Call`/`TailCall` of it, and `canon` and
///   `applied` entries naming it, name the target instead;
/// - a CAF to a CAF: every `Global` of it reads the target's;
/// - a member `pristine` never lowered has no call sites; its `members` entry names the target,
///   so code lowered later on top of the result reaches the new code.
///
/// Every target is compatible with its member: `routes` puts a stand-in in `pristine` where
/// the latest version is called differently. Nothing is appended, so every id means the same
/// in `pristine` and the result, and blocks and pcs don't move: a frame of `pristine` is a
/// frame of the result. `members[from]` names what its calls go to.
pub(crate) fn link(pristine: &Program, routes: &[Route]) -> Program {
    let mut p = pristine.clone();
    let mut funs: HashMap<FunId, FunId> = HashMap::new();
    let mut globals: HashMap<GlobalId, GlobalId> = HashMap::new();
    for r in routes {
        if let Some(from) = pristine.members.get(&r.from).copied() {
            debug_assert!(compatible(from, r.to), "a route to an incompatible target");
            match (from, r.to) {
                (Lowered::Fun { id: a, .. }, Lowered::Fun { id: b, .. }) => {
                    funs.insert(a, b);
                }
                (Lowered::Caf(a), Lowered::Caf(b)) => {
                    globals.insert(a, b);
                }
                _ => {}
            }
        }
        p.members.insert(r.from, r.to);
    }
    let fun = |f: &mut FunId| {
        if let Some(t) = funs.get(f) {
            *f = *t;
        }
    };
    for f in &mut p.funs {
        for b in &mut f.blocks {
            for s in &mut b.stmts {
                match s {
                    Stmt::Let(_, Op::Call { fun: f, .. }) => fun(f),
                    Stmt::Let(_, Op::Global(g)) => {
                        if let Some(t) = globals.get(g) {
                            *g = *t;
                        }
                    }
                    _ => {}
                }
            }
            if let Term::TailCall { fun: f, .. } = &mut b.term {
                fun(f);
            }
        }
    }
    for c in &mut p.canon {
        fun(&mut c.fun);
    }
    for f in p.applied.values_mut() {
        fun(f);
    }
    p
}

/// Whether calls of `from` can name `to` directly: functions of one arity, or two CAFs.
fn compatible(from: Lowered, to: Lowered) -> bool {
    match (from, to) {
        (Lowered::Fun { arity: n, .. }, Lowered::Fun { arity: m, .. }) => n == m,
        (Lowered::Caf(_), Lowered::Caf(_)) => true,
        _ => false,
    }
}

/// Appends to `p` what stands in for the target whose value `value_fn` returns, called as
/// `from` is (B5):
/// - for a function of `n` parameters, a shim `NAME%redirect` of `n` parameters applying the
///   target's value to them, one `CallClosure` at a time;
/// - for a CAF, a global `NAME%redirect` computed by `value_fn`.
fn stand_in(p: &mut Program, from: Lowered, value_fn: FunId) -> Lowered {
    match from {
        Lowered::Fun { id, arity } => {
            let name = format!("{}%redirect", p.funs[id as usize].name);
            p.funs.push(shim(name, arity, value_fn));
            Lowered::Fun {
                id: (p.funs.len() - 1) as FunId,
                arity,
            }
        }
        Lowered::Caf(g) => {
            let name = format!("{}%redirect", p.globals[g as usize].name);
            p.globals.push(Global {
                name,
                init: value_fn,
            });
            Lowered::Caf((p.globals.len() - 1) as GlobalId)
        }
    }
}

/// A function of `n ≥ 1` parameters that applies `value_fn`'s value to them in turn. Each
/// parameter, and each closure, is consumed exactly once (by a `CallClosure` or the final
/// `TailCallClosure`), so it needs no `Inc` or `Dec` (the ownership contract, `ir.rs`).
fn shim(name: String, n: usize, value_fn: FunId) -> Fun {
    assert!(n > 0, "a function has at least one parameter");
    let n = n as u32;
    let params: Vec<u32> = (0..n).collect();
    let mut stmts = vec![Stmt::Let(
        n,
        Op::Call {
            fun: value_fn,
            args: vec![],
        },
    )];
    let mut clo = n;
    for i in 0..n - 1 {
        let v = n + 1 + i;
        stmts.push(Stmt::Let(v, Op::CallClosure { clo, arg: i }));
        clo = v;
    }
    let term = Term::TailCallClosure { clo, arg: n - 1 };
    Fun {
        def: name.clone(),
        name,
        params,
        blocks: vec![Block::new(vec![], stmts, term)],
        vars: 2 * n,
        origin: None,
        binders: vec![],
        members: vec![],
    }
}

/// One version of a redefined member (B5): the original (`def: None`, as stored), or a
/// redefinition.
#[derive(Clone)]
struct Version {
    member: Key,
    /// The name it was redefined as.
    name: String,
    def: Option<Arc<Redefinition>>,
    /// Returns its value; none for a chain's first entry, which nothing routes to.
    value_fn: Option<FunId>,
}

/// A member whose calls a session sends elsewhere: `from` is the member as the store had it
/// when the session started (or as a commit continues it), `to` its latest code.
#[derive(Debug, Clone, PartialEq)]
pub struct RedirectInfo {
    pub name: String,
    pub from: (Hash, u32),
    pub to: (Hash, u32),
}

/// A session's edits (D2c): its program as redefined, and how to type in it. Immutable;
/// each redefinition makes a new one. Shared (`Arc`) by the session, its snapshots' rewinds
/// and its forks (A18).
#[derive(Clone)]
pub struct Edits {
    /// The program the session started with: which snapshots are the session's own.
    base: Arc<Program>,
    /// `base` plus every redefinition lowered, and every stand-in a relink needed,
    /// append-only, never relinked.
    pristine: Arc<Program>,
    /// What the session runs: `base` itself while nothing is routed (every chain holds only
    /// its original member, and no alias is routed), otherwise `pristine` relinked by `routes`
    /// (B5), even with no redirect active: a superseded version still routes to the latest.
    prog: Arc<Program>,
    /// The routes `prog` was linked with: the chains' and the aliases' (`routes`).
    routes: Vec<Route>,
    /// `prog`'s source maps, the redefined members' included.
    maps: Arc<Maps>,
    /// Per original member, its versions, oldest first (B5).
    chains: BTreeMap<Key, Vec<Version>>,
    /// Store members a commit bound (A19) → the original member they continue (B12).
    aliases: BTreeMap<Key, Key>,
    /// The stand-ins in `pristine`, by what they are called as (`Some(n)`: a function of `n`
    /// parameters, `None`: a CAF) and the value function they apply. A relink reuses them, so
    /// a stand-in keeps its id from one relink to the next: a paused frame running one, and a
    /// global one initialised, stay valid.
    stand_ins: BTreeMap<(Option<usize>, FunId), Lowered>,
}

impl Edits {
    /// No edits: the session runs `prog`, located with `maps`.
    pub fn new(prog: Arc<Program>, maps: Arc<Maps>) -> Edits {
        Edits {
            base: prog.clone(),
            pristine: prog.clone(),
            prog,
            routes: Vec::new(),
            maps,
            chains: BTreeMap::new(),
            aliases: BTreeMap::new(),
            stand_ins: BTreeMap::new(),
        }
    }

    /// These edits with `r` added (B4–B7): the new code (or, when `r` is the stored code
    /// again, the stored member) lowered on top of every earlier version, then the program
    /// relinked so that every version of the member, the original included, routes to it.
    /// Expansions of splices are read from and added to `cache`.
    pub fn redefine(
        &self,
        cb: &Codebase,
        cx: &EvalContext,
        r: Redefinition,
        config: &Config,
        cache: &mut Expansions,
    ) -> Result<Edits, Vec<Diagnostic>> {
        let original = self.original(r.old);
        let target = if r.same_as_stored { r.old } else { r.new };
        let mut groups = HashMap::new();
        if !r.same_as_stored {
            groups.insert(r.new.0, (r.name.clone(), r.group.clone()));
        }
        // An entry whose value is the target's: lowering it adds the target, and whatever it
        // reaches beyond `pristine`, and its function is the target's value function.
        let def = r.group.get(r.new.1 as usize).ok_or_else(|| {
            vec![Diagnostic::new(
                "internal",
                "a redefinition without its member",
            )]
        })?;
        let entry = HDef {
            scheme: def.scheme.clone(),
            tyvars: def.tyvars.clone(),
            effects: def.effects.clone(),
            body: HCore::Ref {
                target: TermRef::Def {
                    group: target.0,
                    index: target.1,
                },
                inst: vec![],
            },
        };
        let mut ext = prepare_extension_in(
            cb,
            &Overlay {
                cb,
                groups: &groups,
            },
            cx,
            &self.pristine,
            &entry,
            config,
            &mut Budget::new(config),
            &mut CapturedIo::with_limit(0),
            cache,
        )?;
        let value_fn = ext.entry;
        ext.entry = self.pristine.entry;
        ext.funs[value_fn as usize].name = format!("{}%value", r.name);
        let r = Arc::new(r);
        let mut chains = self.chains.clone();
        let chain = chains.entry(original).or_insert_with(|| {
            vec![Version {
                member: original,
                name: r.name.clone(),
                def: None,
                value_fn: None,
            }]
        });
        chain.push(Version {
            member: target,
            name: r.name.clone(),
            def: (!r.same_as_stored).then(|| r.clone()),
            value_fn: Some(value_fn),
        });
        let mut stand_ins = self.stand_ins.clone();
        let routes = routes(&chains, &self.aliases, &mut ext, &mut stand_ins)?;
        let defs: Vec<(Key, &Redefinition)> = if r.same_as_stored {
            vec![]
        } else {
            vec![(r.new, &*r)]
        };
        let maps = Arc::new(self.maps.extended(cb, &ext, &defs));
        let prog = linked(&self.base, &ext, &routes).map_err(|m| {
            vec![Diagnostic::new(
                "internal",
                format!("invalid relinked Low IR: {m}"),
            )]
        })?;
        Ok(Edits {
            base: self.base.clone(),
            pristine: Arc::new(ext),
            prog,
            routes,
            maps,
            chains,
            aliases: self.aliases.clone(),
            stand_ins,
        })
    }

    /// The original member `member` continues: itself, unless a commit bound it (B12).
    pub fn original(&self, member: (Hash, u32)) -> (Hash, u32) {
        self.aliases.get(&member).copied().unwrap_or(member)
    }

    /// The active redirects: each original member whose latest version isn't itself.
    pub fn redirects(&self) -> Vec<RedirectInfo> {
        self.chains
            .iter()
            .filter_map(|(o, chain)| {
                let last = chain.last()?;
                (last.member != *o).then(|| RedirectInfo {
                    name: last.name.clone(),
                    from: *o,
                    to: last.member,
                })
            })
            .collect()
    }

    /// Whether any redirect is active (`redirects()` is not empty), without listing them.
    pub fn has_redirects(&self) -> bool {
        self.chains
            .iter()
            .any(|(o, chain)| chain.last().is_some_and(|v| v.member != *o))
    }

    /// Whether a commit bound any store member to an original member (B12): a breakpoint the
    /// registry moved onto such a member may then run elsewhere in this session.
    pub fn has_aliases(&self) -> bool {
        !self.aliases.is_empty()
    }

    /// The member new calls of the original member `original` run, when that isn't `original`
    /// itself: its chain's latest version (B5). A breakpoint on `original` resolves there in
    /// this session (B11).
    pub fn latest(&self, original: (Hash, u32)) -> Option<(Hash, u32)> {
        let last = self.chains.get(&original)?.last()?;
        (last.member != original).then_some(last.member)
    }

    /// The source map frames of `member` are located with in `program()`: a redefinition's,
    /// or the stored member's (new code alpha-equal to a stored member the maps had already is
    /// mapped as that member). Else why there is none.
    pub fn source_map(&self, member: (Hash, u32)) -> Result<&SourceMap, String> {
        self.maps.of_member(Some(member)).ok_or_else(|| {
            self.maps
                .failure(Some(member))
                .unwrap_or("the session's program has no source map for it")
                .to_string()
        })
    }

    /// The latest redefinition whose new member is `member`, if any: after a redefine back to
    /// an earlier version's code, its source as given last.
    pub fn redefinition(&self, member: (Hash, u32)) -> Option<&Redefinition> {
        self.chains
            .values()
            .flatten()
            .rev()
            .filter(|v| v.member == member)
            .find_map(|v| v.def.as_deref())
    }

    /// The redefinition the latest version of the chain named `name` runs, if that version
    /// is new code (not the stored code again).
    pub fn redefinition_by_name(&self, name: &str) -> Option<&Redefinition> {
        self.chains
            .values()
            .filter_map(|c| c.last())
            .find(|v| v.name == name)
            .and_then(|v| v.def.as_deref())
    }

    /// Where a probe in a frame of `member` (`None`: the evaluated expression, `entry`) types
    /// (B3): in a redefinition's source, a stored member, or the expression.
    pub fn probe_at<'a>(
        &'a self,
        member: Option<(Hash, u32)>,
        entry: (&'a str, &'a HDef),
    ) -> ProbeAt<'a> {
        match member {
            Some(m) => self.member_at(m),
            None => ProbeAt::Entry(entry.0, entry.1),
        }
    }

    /// Where a probe in a frame of `member` types (B3), as the maps locate its frames: in the
    /// redefinition the maps took its map from, else in the stored member (new code
    /// alpha-equal to a stored member the program had is that member, with its names).
    pub fn member_at(&self, member: (Hash, u32)) -> ProbeAt<'_> {
        match self.redefinition(member) {
            Some(r) if self.maps.is_redefined(member) => ProbeAt::Redefined(r),
            _ => ProbeAt::Member(member.0, member.1),
        }
    }

    /// These edits, with the store member `from` (bound by a commit) continuing `to`'s
    /// original (B12), and the program relinked so that `from`'s calls run what the session
    /// runs for that original (`routes`).
    pub fn with_alias(&self, from: (Hash, u32), to: (Hash, u32)) -> Edits {
        self.with_aliases(&[(from, to)])
    }

    /// `with_alias` for each `(from, to)` in turn, relinking once.
    pub fn with_aliases(&self, pairs: &[(Key, Key)]) -> Edits {
        let mut e = self.clone();
        for &(from, to) in pairs {
            let o = e.original(to);
            e.aliases.insert(from, o);
        }
        e.relinked()
    }

    /// These edits, with every alias of `other` they lack (B12): a commit's aliases, recorded
    /// on a session's earlier edits, carried over to edits made without them (a redefine
    /// prepared before the commit landed), and the program relinked for them. An alias these
    /// edits already have is kept.
    pub fn with_aliases_from(&self, other: &Edits) -> Edits {
        let mut e = self.clone();
        for (from, to) in &other.aliases {
            e.aliases.entry(*from).or_insert(*to);
        }
        e.relinked()
    }

    /// These edits with `prog` linked again for their aliases. Nothing is lowered: an alias's
    /// member enters `pristine` only when a later redefinition lowers it, and at a commit no
    /// alias's member is there yet (the commit made it), so the routes need no new stand-in
    /// and only `members` changes. The program is kept as it is when the routes are.
    fn relinked(mut self) -> Edits {
        let mut p = Program::clone(&self.pristine);
        let routes = routes(&self.chains, &self.aliases, &mut p, &mut self.stand_ins)
            .expect("the chains were linked before");
        if routes == self.routes {
            return self;
        }
        let grew = p.funs.len() != self.pristine.funs.len()
            || p.globals.len() != self.pristine.globals.len();
        debug_assert!(!grew, "an alias needed a stand-in");
        if grew {
            // Were an alias's member lowered already and called differently: `pristine` is
            // append-only, so it would simply grow by the stand-in.
            self.pristine = Arc::new(p);
        }
        self.prog = linked(&self.base, &self.pristine, &routes).expect("a relink validates");
        self.routes = routes;
        self
    }

    /// What the session runs.
    pub fn program(&self) -> &Arc<Program> {
        &self.prog
    }

    /// The source maps of `program()`.
    pub fn maps(&self) -> &Arc<Maps> {
        &self.maps
    }

    /// The program the session started with.
    pub fn base(&self) -> &Arc<Program> {
        &self.base
    }
}

/// What a session runs for `pristine` and its `routes`: `base` itself when nothing is routed
/// (nothing appended is reachable then), else `pristine` linked and validated.
fn linked(
    base: &Arc<Program>,
    pristine: &Program,
    routes: &[Route],
) -> Result<Arc<Program>, String> {
    if routes.is_empty() {
        return Ok(base.clone());
    }
    let p = link(pristine, routes);
    p.validate()?;
    Ok(Arc::new(p))
}

/// The routes `chains` and `aliases` make in `p` (B5): every version of a chain except its
/// latest routes to the latest. A version called differently from the latest routes to a
/// stand-in, appended to `p` unless `stand_ins` has it.
///
/// Then each alias (B12), a store member a commit bound, routes to what the session runs for
/// its original: the original's chain's latest version, or else the original itself when `p`
/// lowered it. So code lowered later that names the committed member (a redefinition checked
/// alone calls the committed siblings and dependents, and an eval names them) runs the
/// session's code, not the committed code. An alias a chain already routes, or that is that
/// target itself, adds nothing; nor does one whose original `p` never lowered: the committed
/// member's own calls are routed in turn. A committed member is its original's code with its
/// references moved, so it is called as the original is; were an unchained original called
/// differently, a stand-in would need a value function, which only a chain's version has, so
/// such an alias is left unrouted.
///
/// One member can sit in two chains: a redefinition alpha-equal to another chain's member
/// shares its hash, and so can two chains' superseded versions. Linking is a single pass,
/// never followed transitively: a call of a routed member names its route's target, even when
/// that target is itself routed elsewhere. When two chains route the same member, the chain
/// whose original sorts last wins: routes come in chain order, and `link` lets a later route
/// overwrite an earlier one.
fn routes(
    chains: &BTreeMap<Key, Vec<Version>>,
    aliases: &BTreeMap<Key, Key>,
    p: &mut Program,
    stand_ins: &mut BTreeMap<(Option<usize>, FunId), Lowered>,
) -> Result<Vec<Route>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let mut stand_in_for = |p: &mut Program, from: Lowered, value_fn: FunId| {
        let key = match from {
            Lowered::Fun { arity, .. } => (Some(arity), value_fn),
            Lowered::Caf(_) => (None, value_fn),
        };
        *stand_ins
            .entry(key)
            .or_insert_with(|| stand_in(p, from, value_fn))
    };
    for chain in chains.values() {
        let Some(last) = chain.last() else { continue };
        let (Some(to), Some(value_fn)) = (p.members.get(&last.member).copied(), last.value_fn)
        else {
            return Err(vec![Diagnostic::new(
                "internal",
                format!("`{}`'s latest version was not lowered", last.name),
            )]);
        };
        let mut seen = vec![last.member];
        for v in chain {
            if seen.contains(&v.member) {
                continue;
            }
            seen.push(v.member);
            let to = match p.members.get(&v.member).copied() {
                Some(from) if !compatible(from, to) => stand_in_for(p, from, value_fn),
                _ => to,
            };
            out.push(Route { from: v.member, to });
        }
    }
    let chained: Vec<Key> = out.iter().map(|r| r.from).collect();
    for (&a, &o) in aliases {
        if chained.contains(&a) {
            continue;
        }
        let (member, value_fn) = match chains.get(&o).and_then(|c| c.last()) {
            Some(last) => (last.member, last.value_fn),
            None => (o, None),
        };
        if a == member {
            continue;
        }
        let Some(to) = p.members.get(&member).copied() else {
            continue;
        };
        let to = match (p.members.get(&a).copied(), value_fn) {
            (Some(from), Some(value_fn)) if !compatible(from, to) => {
                stand_in_for(p, from, value_fn)
            }
            (Some(from), None) if !compatible(from, to) => continue,
            _ => to,
        };
        out.push(Route { from: a, to });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expand::{Phase, prepare};
    use crate::machine::{Shown, run_shown};

    fn cb(defs: &str) -> Codebase {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(defs).unwrap();
        c
    }

    /// The edits of a session over `expr` in a codebase of `defs`, as a session starts them.
    fn edits_for(defs: &str, expr: &str) -> (Codebase, Edits) {
        let c = cb(defs);
        let cx = c.eval_context().unwrap();
        let (d, e) = alang_syntax::parse_eval(expr).unwrap();
        let e = cx.resolve_expr(&d, &e).unwrap();
        let def = cx
            .convert(&alang_types::check_expr(cx.env(), &e).unwrap())
            .unwrap();
        let config = Config::default();
        let prog = prepare(
            &c,
            &cx,
            &def,
            Phase::Eval,
            &config,
            &mut Budget::new(&config),
            &mut CapturedIo::default(),
            &mut Expansions::default(),
        )
        .unwrap();
        let maps = Maps::build(&c, &prog, Some((expr, &def)));
        drop(cx);
        (c, Edits::new(Arc::new(prog), Arc::new(maps)))
    }

    fn redefine(c: &Codebase, edits: &Edits, name: &str, src: &str) -> Edits {
        let cx = c.eval_context().unwrap();
        let r = c.debug_redefinition(&cx, name, src).unwrap();
        edits
            .redefine(c, &cx, r, &Config::default(), &mut Expansions::default())
            .unwrap()
    }

    /// Runs `prog` to its end with leak checks, as `eval` does, and shows its value.
    fn value(prog: &Program) -> String {
        let config = Config::default();
        let (r, heap) = run_shown(
            prog,
            &mut CapturedIo::default(),
            &config,
            &mut Budget::new(&config),
            None,
        );
        assert_eq!(heap.live(), 0, "a leak");
        match r {
            Ok(Shown::Value(s)) => s,
            other => panic!("{other:?}"),
        }
    }

    /// `g` calls `f`; redefining `f` makes `g`'s calls run the new code; the program still
    /// validates; the old function is still there, unchanged (B5).
    #[test]
    fn a_redefinition_redirects_calls_and_keeps_the_old_code() {
        let (cb, edits) = edits_for(
            "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f (f y))))",
            "(g 10)",
        );
        assert_eq!(value(edits.program()), "12");
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        assert_eq!(value(e2.program()), "40");
        assert_eq!(e2.redirects().len(), 1);
        assert!(e2.has_redirects());
        let f = cb.eval_context().unwrap().resolver().term("f").unwrap();
        let Lowered::Fun { id, .. } = edits.program().members[&f] else {
            panic!("f is a function")
        };
        assert_eq!(
            e2.program().funs[id as usize],
            edits.program().funs[id as usize]
        );
        // The original program object is untouched (B15).
        assert_eq!(value(edits.program()), "12");
        assert!(Arc::ptr_eq(e2.base(), edits.program()));
    }

    /// Arity mismatch: same type, different leading lambdas (a `let` between two `fn`s ends
    /// them), both ways (B5 shims).
    #[test]
    fn a_different_arity_goes_through_a_shim() {
        let (cb, edits) = edits_for(
            "(def add (fn (a b) (+ a b)))\n(def use2 (fn (n) (add n 1)))",
            "(use2 5)",
        );
        let e2 = redefine(
            &cb,
            &edits,
            "add",
            "(def add (fn (a) (let ((k a)) (fn (b) (* k b)))))",
        );
        assert_eq!(value(e2.program()), "5");
        // A stand-in keeps its id and code through later relinks (a paused frame may run it).
        let add = cb.eval_context().unwrap().resolver().term("add").unwrap();
        let Lowered::Fun { id: shim, arity: 2 } = e2.program().members[&add] else {
            panic!("add calls a 2-ary shim")
        };
        assert_eq!(e2.program().funs[shim as usize].name, "add%redirect");
        let e3 = redefine(
            &cb,
            &e2,
            "add",
            "(def add (fn (a) (let ((k a)) (fn (b) (- k b)))))",
        );
        assert_eq!(value(e3.program()), "4");
        assert_eq!(
            e3.program().funs[shim as usize],
            e2.program().funs[shim as usize]
        );
        let (cb, edits) = edits_for(
            "(def inc (fn (a) (let ((k a)) (fn (b) (+ k b)))))\n(def u (fn (n) ((inc n) 1)))",
            "(u 5)",
        );
        let e2 = redefine(&cb, &edits, "inc", "(def inc (fn (a b) (- a b)))");
        assert_eq!(value(e2.program()), "4");
        let inc = cb.eval_context().unwrap().resolver().term("inc").unwrap();
        let Lowered::Fun { id, arity: 1 } = e2.program().members[&inc] else {
            panic!("inc calls a 1-ary shim")
        };
        assert_eq!(e2.program().funs[id as usize].name, "inc%redirect");
    }

    /// A CAF redirected; a function redefined as a CAF (B5).
    #[test]
    fn cafs_redirect_both_ways() {
        let (cb, edits) = edits_for("(def k 3)\n(def m (fn (n) (* n k)))", "(m 2)");
        assert_eq!(
            value(redefine(&cb, &edits, "k", "(def k 5)").program()),
            "10"
        );
        let (cb, edits) = edits_for(
            "(def twice : (-> Int (! [] Int)) (fn (n) (* n 2)))\n(def m (fn (n) (twice n)))",
            "(m 4)",
        );
        let e2 = redefine(
            &cb,
            &edits,
            "twice",
            "(def twice (let ((c 3)) (fn (n) (* n c))))",
        );
        assert_eq!(value(e2.program()), "12");
        // A CAF redefined as a function reads a stand-in global.
        let (cb, edits) = edits_for("(def h (let ((c 3)) (fn (n) (* n c))))", "(h 2)");
        let e2 = redefine(&cb, &edits, "h", "(def h (fn (n) (+ n 10)))");
        assert_eq!(value(e2.program()), "12");
        // The stand-in global keeps its id and initialiser through later relinks (a run may
        // hold its value already).
        let h = cb.eval_context().unwrap().resolver().term("h").unwrap();
        let Lowered::Caf(g) = e2.program().members[&h] else {
            panic!("h reads a stand-in global")
        };
        assert_eq!(e2.program().globals[g as usize].name, "h%redirect");
        let e3 = redefine(&cb, &e2, "h", "(def h (fn (n) (+ n 20)))");
        assert_eq!(value(e3.program()), "22");
        assert_ne!(e3.program().members[&h], Lowered::Caf(g));
        assert_eq!(
            e3.program().globals[g as usize],
            e2.program().globals[g as usize]
        );
    }

    /// A canonical-via function redefined: `canon` names the new code (B5).
    #[test]
    fn canon_names_the_new_code() {
        let (cb, edits) = edits_for(
            "(data K (canonical-via k-view) (K Int))\n\
             (def k-view (fn (k) (match k ((K n) n))))",
            "(eq (K 1) (K 11))",
        );
        assert_eq!(value(edits.program()), "false");
        let e2 = redefine(
            &cb,
            &edits,
            "k-view",
            "(def k-view (fn (k) (match k ((K n) (if (< n 10) n (- n 10))))))",
        );
        assert_eq!(value(e2.program()), "true");
        let Lowered::Fun { id, .. } = e2.program().members[&e2.redirects()[0].to] else {
            panic!("k-view is a function")
        };
        assert_eq!(e2.program().canon[0].fun, id);
    }

    /// The stored code as a first redefinition changes nothing: the session runs its start
    /// program itself (B5, B15).
    #[test]
    fn the_stored_code_first_keeps_the_start_program() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))", "(f 10)");
        let e = redefine(&cb, &edits, "f", "(def f (fn (x) (+ x 1)))");
        assert!(Arc::ptr_eq(e.program(), e.base()));
        assert!(e.redirects().is_empty() && !e.has_redirects());
        assert_eq!(value(e.program()), "11");
    }

    /// A redefine back to an earlier version's code (alpha-equal: the same member) quotes the
    /// latest source, in probes and in maps.
    #[test]
    fn back_to_an_earlier_version_quotes_the_latest_source() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))", "(f 10)");
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let e3 = redefine(&cb, &e2, "f", "(def f (fn (x) (* x 3)))");
        let e4 = redefine(&cb, &e3, "f", "(def f (fn (y) (* y 2)))");
        let v1 = e2.redirects()[0].to;
        assert_eq!(e4.redirects()[0].to, v1);
        assert_eq!(value(e4.program()), "20");
        assert!(e4.redefinition(v1).unwrap().source.contains("(* y 2)"));
        let map = e4.maps().of_member(Some(v1)).unwrap();
        assert!(
            map.text(map.body()).contains('y'),
            "{}",
            map.text(map.body())
        );
    }

    /// One member in two chains (`routes`): f and g both redefined to one body X (one member),
    /// then each again. Their own calls reach their latest code; X's calls go where the chain
    /// whose original sorts last sends them.
    #[test]
    fn a_member_in_two_chains_routes_as_the_last_chain_says() {
        let (cb, edits) = edits_for(
            "(def f (fn (x) (+ x 1)))\n(def g (fn (x) (* x 2)))",
            "(+ (f 1) (g 1))",
        );
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (+ x 100)))");
        let e3 = redefine(&cb, &e2, "g", "(def g (fn (x) (+ x 100)))");
        let x = e2.redirects()[0].to;
        assert!(e3.redirects().iter().all(|r| r.to == x));
        let e4 = redefine(&cb, &e3, "f", "(def f (fn (x) (+ x 10)))");
        let e5 = redefine(&cb, &e4, "g", "(def g (fn (x) (+ x 20)))");
        assert_eq!(value(e5.program()), "32");
        let cx = cb.eval_context().unwrap();
        let (f, g) = (
            cx.resolver().term("f").unwrap(),
            cx.resolver().term("g").unwrap(),
        );
        let latest = |o| e5.redirects().iter().find(|r| r.from == o).unwrap().to;
        let winner = if f > g { latest(f) } else { latest(g) };
        let p = e5.program();
        assert_eq!(p.members[&x], p.members[&winner]);
    }

    /// Chain and back (A15, B5): the original points at the latest; back to the stored code
    /// removes the redirect.
    #[test]
    fn a_chain_routes_to_the_latest_and_back_removes_it() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))", "(f 10)");
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let e3 = redefine(&cb, &e2, "f", "(def f (fn (x) (* x 3)))");
        assert_eq!(value(e3.program()), "30");
        assert_eq!(e3.redirects().len(), 1);
        let e4 = redefine(&cb, &e3, "f", "(def f (fn (x) (+ x 1)))");
        assert_eq!(value(e4.program()), "11");
        assert!(e4.redirects().is_empty() && !e4.has_redirects());
        // The superseded versions still route to the stored code, so the copy is still run.
        assert!(!Arc::ptr_eq(e4.program(), e4.base()));
    }

    /// A commit's aliases survive edits made without them (B12): `with_aliases_from` carries
    /// over the ones missing and keeps the ones present.
    #[test]
    fn aliases_carry_over_to_edits_made_without_them() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))", "(g 1)");
        let cx = cb.eval_context().unwrap();
        let (f, g) = (
            cx.resolver().term("f").unwrap(),
            cx.resolver().term("g").unwrap(),
        );
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let committed = e2.latest(f).expect("f is redirected");
        // The commit recorded its alias on the edits the session had then; a redefine
        // prepared before it made `e3` from `e2`, without it.
        let aliased = e2.with_alias(committed, f);
        let e3 = redefine(&cb, &e2, "f", "(def f (fn (x) (* x 3)))");
        assert_eq!(e3.original(committed), committed);
        let merged = e3.with_aliases_from(&aliased);
        assert!(merged.has_aliases());
        assert_eq!(merged.original(committed), f);
        assert_eq!(merged.redirects(), e3.redirects());
        assert!(Arc::ptr_eq(merged.program(), e3.program()));
        // An alias already present wins over the other edits'.
        let own = e3.with_alias(committed, g);
        assert_eq!(own.with_aliases_from(&aliased).original(committed), g);
    }

    /// A committed member continues its original's latest code (B12): `members` names that
    /// code for it, so code lowered later that names it runs the session's code. Recording
    /// the alias adds no function.
    #[test]
    fn an_alias_is_routed_to_the_latest_code() {
        let (cb, edits) = edits_for(
            "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))\n\
             (def od (fn (n) (if (< n 1) false (ev (- n 1)))))",
            "(ev 4)",
        );
        let cx = cb.eval_context().unwrap();
        let (ev, od) = (
            cx.resolver().term("ev").unwrap(),
            cx.resolver().term("od").unwrap(),
        );
        let e2 = redefine(
            &cb,
            &edits,
            "od",
            "(def od (fn (n) (if (< n 1) true (ev (- n 1)))))",
        );
        let latest = e2.latest(od).expect("od is redirected");
        // A member of the committed group, standing for `od` (any member the program lacks).
        let committed = (Hash::of(b"committed od"), 1);
        let aliased = e2.with_alias(committed, od);
        let p = aliased.program();
        assert_eq!(p.members[&committed], p.members[&latest]);
        assert_eq!(p.funs, e2.program().funs);
        assert!(!aliased.pristine.members.contains_key(&committed));
        // An unchained original lowered in the program: its own code.
        let other = (Hash::of(b"committed ev"), 0);
        let both = aliased.with_aliases_from(&e2.with_alias(other, ev));
        assert_eq!(both.program().members[&other], both.program().members[&ev]);
        // An alias that a chain already routes, or that is the latest itself, changes nothing.
        let same = e2.with_alias(latest, od);
        assert!(Arc::ptr_eq(same.program(), e2.program()));
    }

    /// A superseded version routes to the latest too: code still running it that recurses
    /// reaches the latest code (A15). And back at the stored code, the versions route there.
    #[test]
    fn a_superseded_version_routes_to_the_latest() {
        let (cb, edits) = edits_for("(def f (fn (x) (if (< x 1) 0 (+ 1 (f (- x 1))))))", "(f 3)");
        let e2 = redefine(
            &cb,
            &edits,
            "f",
            "(def f (fn (x) (if (< x 1) 0 (+ 2 (f (- x 1))))))",
        );
        let e3 = redefine(
            &cb,
            &e2,
            "f",
            "(def f (fn (x) (if (< x 1) 0 (+ 3 (f (- x 1))))))",
        );
        let cx = cb.eval_context().unwrap();
        let v1 = e2.redirects()[0].to;
        let Lowered::Fun { id: v1_id, .. } = e2.program().members[&v1] else {
            panic!("v1 is a function")
        };
        let Lowered::Fun { id: v2_id, .. } = e3.program().members[&e3.redirects()[0].to] else {
            panic!("v2 is a function")
        };
        // v1's recursive call names v2's function in e3.
        let calls = |p: &Program, f: FunId| -> Vec<FunId> {
            p.funs[f as usize]
                .blocks
                .iter()
                .flat_map(|b| b.stmts.iter())
                .filter_map(|s| match s {
                    Stmt::Let(_, Op::Call { fun, .. }) => Some(*fun),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(calls(e2.program(), v1_id), vec![v1_id]);
        assert_eq!(calls(e3.program(), v1_id), vec![v2_id]);
        assert_eq!(value(e3.program()), "9");
        let back = redefine(
            &cb,
            &e3,
            "f",
            "(def f (fn (x) (if (< x 1) 0 (+ 1 (f (- x 1))))))",
        );
        let o = cx.resolver().term("f").unwrap();
        let Lowered::Fun { id: o_id, .. } = back.program().members[&o] else {
            panic!("f is a function")
        };
        assert_eq!(calls(back.program(), v1_id), vec![o_id]);
        assert_eq!(calls(back.program(), v2_id), vec![o_id]);
        assert_eq!(value(back.program()), "3");
    }

    /// A recursive group's member: the sibling reaches the new code through the redirect.
    #[test]
    fn a_group_member_is_redirected_alone() {
        let (cb, edits) = edits_for(
            "(def ev (fn (n) (if (eq n 0) true (od (- n 1)))))\n\
             (def od (fn (n) (if (eq n 0) false (ev (- n 1)))))",
            "(od 3)",
        );
        assert_eq!(value(edits.program()), "true");
        let e2 = redefine(
            &cb,
            &edits,
            "ev",
            "(def ev (fn (n) (if (eq n 0) false (od (- n 1)))))",
        );
        assert_eq!(value(e2.program()), "false");
    }

    /// A member the program never lowered: its new code is lowered and `members` names it,
    /// so code lowered on top later reaches it (B6).
    #[test]
    fn a_member_the_program_never_lowered_is_named_in_members() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))\n(def g (fn (y) y))", "(g 1)");
        let f = cb.eval_context().unwrap().resolver().term("f").unwrap();
        assert!(!edits.program().members.contains_key(&f));
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let new = e2.redirects()[0].to;
        assert_eq!(e2.program().members[&f], e2.program().members[&new]);
        assert_eq!(e2.maps().name(Some(new)), "f");
    }

    /// A redefinition whose body is a stage-0 splice is expanded where it is lowered (B4).
    #[test]
    fn a_spliced_redefinition_is_expanded() {
        let (cb, edits) = edits_for("(def k : Int 3)\n(def m (fn (n) (* n k)))", "(m 2)");
        let e2 = redefine(&cb, &edits, "k", "(def k : Int (splice (quote (+ 2 5))))");
        assert_eq!(value(e2.program()), "14");
    }

    /// Probes in a redefined member's frames type in its source, others as before (B3).
    #[test]
    fn probes_pick_the_redefinition() {
        let (cb, edits) = edits_for("(def f (fn (x) (+ x 1)))", "(f 10)");
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let f = cb.eval_context().unwrap().resolver().term("f").unwrap();
        let new = e2.redirects()[0].to;
        // Any HIR does for the expression: only `Entry` reads it.
        let def = e2.redefinition(new).unwrap().group[0].clone();
        assert!(
            matches!(e2.probe_at(Some(new), ("x", &def)), ProbeAt::Redefined(r) if r.new == new)
        );
        assert!(matches!(
            e2.probe_at(Some(f), ("x", &def)),
            ProbeAt::Member(..)
        ));
        assert!(matches!(e2.probe_at(None, ("x", &def)), ProbeAt::Entry(..)));
        assert_eq!(e2.redefinition(new).unwrap().name, "f");
        assert!(e2.redefinition(f).is_none());
    }

    /// New code alpha-equal to a stored member the program has is that member: the maps keep
    /// its stored map, so its probes type there too, not in the redefinition (B3, B7).
    #[test]
    fn new_code_equal_to_a_stored_member_probes_as_it() {
        let (cb, edits) = edits_for(
            "(def dbl (fn (y) (* y 2)))\n(def f (fn (x) (+ x 1)))",
            "(+ (dbl 1) (f 1))",
        );
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        let dbl = cb.eval_context().unwrap().resolver().term("dbl").unwrap();
        assert_eq!(e2.redirects()[0].to, dbl);
        assert!(!e2.maps().is_redefined(dbl));
        assert_eq!(e2.maps().name(Some(dbl)), "dbl");
        let def = e2.redefinition(dbl).unwrap().group[0].clone();
        assert!(matches!(
            e2.probe_at(Some(dbl), ("x", &def)),
            ProbeAt::Member(..)
        ));
        assert!(matches!(e2.member_at(dbl), ProbeAt::Member(..)));
        // Not in the program: the redefinition maps it, and probes type there.
        let (cb, edits) = edits_for(
            "(def dbl (fn (y) (* y 2)))\n(def f (fn (x) (+ x 1)))",
            "(f 1)",
        );
        let e2 = redefine(&cb, &edits, "f", "(def f (fn (x) (* x 2)))");
        assert!(e2.maps().is_redefined(dbl));
        assert!(matches!(e2.member_at(dbl), ProbeAt::Redefined(_)));
    }

    /// `link` rewrites exactly the calls of the routed function (B5).
    #[test]
    fn link_rewrites_only_the_routed_calls() {
        let (cb, edits) = edits_for(
            "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f (f y))))",
            "(g 10)",
        );
        let cx = cb.eval_context().unwrap();
        let p = edits.program();
        let f = cx.resolver().term("f").unwrap();
        let g = cx.resolver().term("g").unwrap();
        let (Lowered::Fun { id: a, .. }, to @ Lowered::Fun { id: b, .. }) =
            (p.members[&f], p.members[&g])
        else {
            panic!("functions")
        };
        let linked = link(p, &[Route { from: f, to }]);
        assert_eq!(linked.funs.len(), p.funs.len());
        assert_eq!(linked.members[&f], to);
        let mut rewritten = 0;
        for (before, after) in p.funs.iter().zip(&linked.funs) {
            let mut expected = before.clone();
            for blk in &mut expected.blocks {
                for s in &mut blk.stmts {
                    if let Stmt::Let(_, Op::Call { fun, .. }) = s
                        && *fun == a
                    {
                        *fun = b;
                        rewritten += 1;
                    }
                }
                if let Term::TailCall { fun, .. } = &mut blk.term
                    && *fun == a
                {
                    *fun = b;
                    rewritten += 1;
                }
            }
            assert_eq!(after, &expected);
        }
        // `g`'s two calls of `f`.
        assert_eq!(rewritten, 2);
    }
}
