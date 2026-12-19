//! The hashed IR → Low IR: top-level functions and CAFs, ANF with join points, known calls and
//! curry wrappers, and closure conversion. `matchc` compiles `match`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use alang_store::{HCore, HDef, HTy, Hash, TermRef, TyRef};
use alang_syntax::Lit;

use crate::LowerError;
use crate::builder::FnBuilder;
use crate::collect::{Collected, Source, collect};
use crate::ctors::Ctors;
use crate::free::free_vars;
use crate::ir::*;
use crate::spec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowerOptions {
    /// Whether `quote` may be lowered (false when building a native binary).
    pub allow_quote: bool,
    /// Whether to clone polymorphic definitions per element class at direct saturated calls
    /// (P4 spec §4.3; native builds only, everything else keeps the generic Low IR).
    pub specialize: bool,
}

/// Lowers `entry` (an expression converted by `EvalContext::convert`) and everything it reaches.
/// The program's entry function takes no arguments and returns the expression's value.
pub fn lower(src: &dyn Source, entry: &HDef) -> Result<Program, LowerError> {
    let collected = collect(src, entry).map_err(LowerError::Source)?;
    lower_collected(
        &collected,
        entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
}

/// Lowers an already collected (and, for staging, expanded) program.
pub fn lower_collected(
    collected: &Collected,
    entry: &HDef,
    opts: LowerOptions,
) -> Result<Program, LowerError> {
    let mut p = Lowerer::new(collected, opts).program(entry, "expr")?;
    crate::rc::insert(&mut p);
    Ok(p)
}

/// The name (and `Fun.def`) of an extension's entry function. It differs from the base's
/// `expr`, whose nodes are numbered in another expression.
pub const EXTENSION_ENTRY: &str = "expr%debug";

/// Lowers `entry` on top of `base`: every function, global, constructor and code reference of
/// `base` keeps its id, and only what `entry` needs beyond `base` is added (after `base`'s).
/// `collected` must contain what `entry` reaches; members already in `base.members` are not
/// lowered again. The result's entry is `entry`'s function, named `EXTENSION_ENTRY`.
///
/// Curry wrappers are not shared with `base`: a partial application the extension makes has a
/// different function id than an equal one `base` made (both behave the same).
///
/// Extensions are interpreter-only, so `opts.specialize` is ignored: nothing is cloned.
pub fn lower_extension(
    base: &Program,
    collected: &Collected,
    entry: &HDef,
    opts: LowerOptions,
) -> Result<Program, LowerError> {
    let opts = LowerOptions {
        specialize: false,
        ..opts
    };
    let mut p = Lowerer::extending(base, collected, opts).program(entry, EXTENSION_ENTRY)?;
    // `base`'s functions are already reference-counted.
    for f in &mut p.funs[base.funs.len()..] {
        crate::rc::insert_fun(f);
    }
    Ok(p)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Callee {
    Fun(FunId),
    /// A primitive and, at a direct array site, its array's element type (P3).
    Prim(Prim, Elem),
    /// Operation `index` of a user effect: a saturated call performs it (V7).
    Op(EffectId, u32),
}

/// Where an expression's value goes.
#[derive(Clone, Copy)]
pub(crate) enum Cont {
    /// Returned from the function.
    Tail,
    /// Passed to this join block.
    Join(BlockId),
    /// Kept in a variable; lowering continues in the current block.
    Value,
}

/// What a definition's lowering needs to know about the definition.
pub(crate) struct DefCtx {
    /// The group `TermRef::Local` refers to.
    group: Option<Hash>,
    origin: Option<(Hash, u32)>,
    pub(crate) name: String,
    /// How the definition's HIR nodes are numbered.
    pub(crate) nodes: Nodes,
    /// The element class of each of the definition's scheme variables in a specialised clone
    /// (P4 spec §4.1); empty for generic code (every class `Any`).
    pub(crate) env: Vec<Elem>,
}

/// How a definition's HIR nodes are numbered for origins.
pub(crate) enum Nodes {
    /// By `HCore::preorder` position in this body (keyed by node address: the body is borrowed
    /// from `Collected`, or the entry, for the whole lowering).
    Index(HashMap<*const HCore, NodeId>),
    /// Every node is this one (an expanded splice: its stored body, node 0).
    Fixed(NodeId),
}

impl Nodes {
    pub(crate) fn of_body(body: &HCore) -> Nodes {
        Nodes::Index(
            body.preorder()
                .into_iter()
                .enumerate()
                .map(|(i, e)| (e as *const HCore, i as NodeId))
                .collect(),
        )
    }

    pub(crate) fn of(&self, e: &HCore) -> NodeId {
        match self {
            Nodes::Index(m) => m.get(&(e as *const HCore)).copied().unwrap_or(NO_NODE),
            Nodes::Fixed(n) => *n,
        }
    }

    /// Whether nodes other than function bodies are marked (an expanded splice's are all one
    /// node, which only its body mark names).
    fn marks(&self) -> bool {
        matches!(self, Nodes::Index(_))
    }

    /// The binding site `(node, arm, index)`; none in an expanded splice, whose stored body
    /// binds nothing.
    pub(crate) fn site(&self, node: &HCore, arm: u32, index: u32) -> Binder {
        match self {
            Nodes::Index(_) => Binder {
                node: self.of(node),
                arm,
                index,
            },
            Nodes::Fixed(_) => Binder::NONE,
        }
    }
}

/// A variable in scope and the binding site it holds.
#[derive(Clone, Copy)]
pub(crate) struct Bound {
    pub var: Var,
    pub site: Binder,
    /// A `letrec` member (LR1): `var` is a closure of its group (any member's: they all hold the
    /// group's captures, `n` of them), and the member is the function `F` over that
    /// environment. Its value is re-made from `var` (`remake`); a call passes `var` to `F`.
    pub code: Option<(FunId, u32)>,
}

impl Bound {
    /// A scope slot nothing in the function holds (a lambda's uncaptured outer variables).
    const ABSENT: Bound = Bound {
        var: Var::MAX,
        site: Binder::NONE,
        code: None,
    };
}

/// Pushes `var` holding `site` onto `scope`, recording the binder.
pub(crate) fn bind(fb: &mut FnBuilder, scope: &mut Vec<Bound>, var: Var, site: Binder) {
    fb.bind(var, site);
    scope.push(Bound {
        var,
        site,
        code: None,
    });
}

/// Marks that `e` begins evaluating at the current point (see `Lowerer::expr`).
pub(crate) fn mark(fb: &mut FnBuilder, cx: &DefCtx, e: &HCore) {
    let node = cx.nodes.of(e);
    if cx.nodes.marks() && node != NO_NODE {
        fb.mark(node, false);
    }
}

/// Marks `body` as its function's body (unless it is a lambda, which builds a closure).
fn body_mark(fb: &mut FnBuilder, cx: &DefCtx, body: &HCore) {
    if !matches!(body, HCore::Lam { .. }) {
        fb.mark(cx.nodes.of(body), true);
    }
}

pub(crate) struct Lowerer<'a> {
    c: &'a Collected,
    opts: LowerOptions,
    /// What quoted code names, without duplicates.
    code_refs: Vec<CodeRef>,
    pub(crate) ctors: Ctors,
    funs: Vec<Option<Fun>>,
    globals: Vec<Global>,
    known: HashMap<(Hash, u32), Lowered>,
    /// Name, origin and arity of every known function (their bodies may not exist yet).
    sigs: HashMap<FunId, Sig>,
    wrappers: HashMap<(Callee, usize), FunId>,
    lambdas: u32,
    /// The members of the program being extended (see `lower_extension`): already lowered,
    /// so `declare` and `define_all` leave them alone.
    inherited: HashSet<(Hash, u32)>,
    /// The user effects lowered code performs or handles, by `EffectId` (V7).
    effects: Vec<EffectInfo>,
    effect_ids: HashMap<Hash, EffectId>,
    /// `%apply{m}`, by m (see `Program.applies`).
    applies: BTreeMap<u32, FunId>,
    /// See `Program.canon` and `Program.applied`.
    canon: Vec<CanonInfo>,
    applied: BTreeMap<(Hash, u32), FunId>,
    /// Element-class specialisation (P4 spec §4): each member's relevant scheme variables
    /// (empty unless `opts.specialize`), its clones by key (the classes of its relevant
    /// variables, in index order), how many clones it has, and the clones still to lower.
    relevant: spec::Relevant,
    clones: HashMap<((Hash, u32), Vec<Elem>), FunId>,
    clone_count: HashMap<(Hash, u32), usize>,
    pending: Vec<((Hash, u32), Vec<Elem>, FunId)>,
}

/// At most this many clones per member (P4 spec §4.3): it bounds code size when a definition
/// is used at many element classes (e.g. 4^k keys for k relevant variables). Calls past the cap
/// use the generic function.
const MAX_CLONES: usize = 8;

/// A known function's name, origin and arity.
type Sig = (String, Option<(Hash, u32)>, usize);

/// The number of leading lambdas: a top-level definition's arity.
pub(crate) fn lambdas(mut e: &HCore) -> usize {
    let mut n = 0;
    while let HCore::Lam { body, .. } = e {
        n += 1;
        e = body;
    }
    n
}

fn lookup_bound(scope: &[Bound], index: u32) -> Result<Bound, LowerError> {
    scope
        .len()
        .checked_sub(1 + index as usize)
        .map(|p| scope[p])
        .filter(|b| b.var != Var::MAX)
        .ok_or_else(|| LowerError::Internal(format!("unbound variable {index}")))
}

/// The variable holding `index`'s value. A `letrec` member's slot holds no such variable (its
/// value is re-made, see `Bound::code`), so it is refused.
fn lookup(scope: &[Bound], index: u32) -> Result<Var, LowerError> {
    let b = lookup_bound(scope, index)?;
    match b.code {
        None => Ok(b.var),
        Some(_) => Err(LowerError::Internal(format!(
            "variable {index} is a letrec member, whose value must be re-made"
        ))),
    }
}

/// The closure of `letrec` member `f` over `env`, a closure of its group that holds `n`
/// captures.
fn remake(fb: &mut FnBuilder, f: FunId, env: Var, n: u32) -> Var {
    let captured = (0..n)
        .map(|k| fb.emit(Op::Field { obj: env, index: k }))
        .collect();
    fb.emit(Op::MakeClosure { fun: f, captured })
}

pub(crate) fn constant(l: &Lit) -> Const {
    match l {
        Lit::Int(n) => Const::Int(*n),
        Lit::Float(x) => Const::Float(*x),
        Lit::Str(s) => Const::Str(s.clone()),
        Lit::Char(c) => Const::Char(*c),
        Lit::Bytes(b) => Const::Bytes(b.clone()),
        Lit::Bool(b) => Const::Bool(*b),
        Lit::Unit => Const::Unit,
    }
}

/// Gives `v` to `cont`. Returns it when lowering continues in the current block.
pub(crate) fn deliver(fb: &mut FnBuilder, v: Var, cont: Cont) -> Option<Var> {
    match cont {
        Cont::Value => Some(v),
        Cont::Tail => {
            fb.terminate(Term::Ret(v));
            None
        }
        Cont::Join(b) => {
            fb.terminate(Term::Jump {
                target: b,
                args: vec![v],
            });
            None
        }
    }
}

/// The continuation for the branches of an `if` or `match`. In value position the branches meet
/// at a new join block, whose parameter is the result.
pub(crate) fn branch_cont(fb: &mut FnBuilder, cont: Cont) -> (Cont, Option<(BlockId, Var)>) {
    match cont {
        Cont::Value => {
            let (j, ps) = fb.block(1);
            (Cont::Join(j), Some((j, ps[0])))
        }
        c => (c, None),
    }
}

impl<'a> Lowerer<'a> {
    fn new(c: &'a Collected, opts: LowerOptions) -> Self {
        Lowerer {
            c,
            opts,
            code_refs: Vec::new(),
            ctors: Ctors::new(&c.data),
            funs: Vec::new(),
            globals: Vec::new(),
            known: HashMap::new(),
            sigs: HashMap::new(),
            wrappers: HashMap::new(),
            lambdas: 0,
            inherited: HashSet::new(),
            effects: Vec::new(),
            effect_ids: HashMap::new(),
            applies: BTreeMap::new(),
            canon: Vec::new(),
            applied: BTreeMap::new(),
            relevant: if opts.specialize {
                spec::relevant(c)
            } else {
                spec::Relevant::new()
            },
            clones: HashMap::new(),
            clone_count: HashMap::new(),
            pending: Vec::new(),
        }
    }

    /// A lowerer that adds to `base` (see `lower_extension`).
    fn extending(base: &Program, c: &'a Collected, opts: LowerOptions) -> Self {
        let mut ctors = Ctors::from_program(base);
        ctors.add(&c.data);
        let sigs = base
            .members
            .iter()
            .filter_map(|(k, l)| match *l {
                Lowered::Fun { id, arity } => {
                    Some((id, (base.funs[id as usize].name.clone(), Some(*k), arity)))
                }
                Lowered::Caf(_) => None,
            })
            .collect();
        Lowerer {
            c,
            opts,
            code_refs: base.code_refs.clone(),
            ctors,
            funs: base.funs.iter().cloned().map(Some).collect(),
            globals: base.globals.clone(),
            known: base.members.iter().map(|(k, l)| (*k, *l)).collect(),
            sigs,
            wrappers: HashMap::new(),
            // Only names lambda functions (`NAME/fnK`), so that the extension's don't repeat
            // base names; ids come from `reserve`.
            lambdas: base.funs.len() as u32,
            inherited: base.members.keys().copied().collect(),
            effects: base.effects.clone(),
            effect_ids: base
                .effects
                .iter()
                .enumerate()
                .map(|(i, e)| (e.hash, i as EffectId))
                .collect(),
            applies: base.applies.clone(),
            canon: base.canon.clone(),
            applied: base.applied.clone(),
            // An extension never specialises (see `lower_extension`).
            relevant: spec::Relevant::new(),
            clones: HashMap::new(),
            clone_count: HashMap::new(),
            pending: Vec::new(),
        }
    }

    fn reserve(&mut self) -> FunId {
        self.funs.push(None);
        (self.funs.len() - 1) as FunId
    }

    /// Gives every collected definition a function (arity ≥ 1) or a global (a CAF).
    fn declare(&mut self) {
        let c = self.c;
        for ((h, i), m) in &c.terms {
            // Already lowered in the program being extended.
            if self.inherited.contains(&(*h, *i)) {
                continue;
            }
            let arity = lambdas(&m.def.body);
            let k = if arity > 0 {
                let id = self.reserve();
                self.sigs
                    .insert(id, (m.name.clone(), Some((*h, *i)), arity));
                Lowered::Fun { id, arity }
            } else {
                let init = self.reserve();
                self.globals.push(Global {
                    name: m.name.clone(),
                    init,
                });
                Lowered::Caf((self.globals.len() - 1) as GlobalId)
            };
            self.known.insert((*h, *i), k);
        }
    }

    fn define_all(&mut self) -> Result<(), LowerError> {
        let c = self.c;
        for ((h, i), m) in &c.terms {
            // Already lowered in the program being extended.
            if self.inherited.contains(&(*h, *i)) {
                continue;
            }
            let nodes = if c.expanded.contains(&(*h, *i)) {
                Nodes::Fixed(0)
            } else {
                Nodes::of_body(&m.def.body)
            };
            let cx = DefCtx {
                group: Some(*h),
                origin: Some((*h, *i)),
                name: m.name.clone(),
                nodes,
                env: Vec::new(),
            };
            match self.known[&(*h, *i)] {
                Lowered::Fun { id, arity } => {
                    let f = self.lam_fun(&cx, arity, &m.def.body)?;
                    self.funs[id as usize] = Some(f);
                }
                Lowered::Caf(g) => {
                    let init = self.globals[g as usize].init;
                    let f = self.body_fun(&cx, &m.def.body)?;
                    self.funs[init as usize] = Some(f);
                }
            }
        }
        Ok(())
    }

    /// The function of `arity` parameters, `body`'s leading lambdas, that returns the value of
    /// what is under them.
    fn lam_fun(&mut self, cx: &DefCtx, arity: usize, body: &HCore) -> Result<Fun, LowerError> {
        let mut fb = FnBuilder::new(&cx.name, &cx.name, cx.origin);
        let mut scope = Vec::new();
        let mut body = body;
        for _ in 0..arity {
            let HCore::Lam { body: b, .. } = body else {
                return Err(LowerError::Internal("arity miscounted".into()));
            };
            let v = fb.param();
            bind(&mut fb, &mut scope, v, cx.nodes.site(body, 0, 0));
            body = b;
        }
        // The leading lambdas are not marked: they are this function, which nothing in it
        // evaluates (a path naming them is the definition's entry, its body mark).
        body_mark(&mut fb, cx, body);
        self.expr(&mut fb, cx, &mut scope, body, Cont::Tail)?;
        fb.finish()
    }

    /// A 1-ary function applying the member `m`: its own function when it has one parameter,
    /// otherwise a wrapper `name` (`(fn (x) (m x))`) that belongs to no definition.
    fn one_ary(&mut self, m: (Hash, u32), name: String) -> Result<FunId, LowerError> {
        let k = self.known.get(&m).copied().ok_or_else(|| {
            LowerError::Internal(format!("{name}: member {} was not collected", m.0.short()))
        })?;
        if let Lowered::Fun { id, arity: 1 } = k {
            return Ok(id);
        }
        // The wrapper's types are never read by lowering.
        let body = HCore::Lam {
            param_ty: HTy::Con(TyRef::Builtin("Int".into()), vec![]),
            body: Box::new(HCore::App(
                Box::new(HCore::Ref {
                    target: TermRef::Def {
                        group: m.0,
                        index: m.1,
                    },
                    inst: vec![],
                }),
                Box::new(HCore::Var {
                    index: 0,
                    inst: vec![],
                }),
            )),
        };
        let cx = DefCtx {
            group: None,
            origin: None,
            name,
            nodes: Nodes::Fixed(NO_NODE),
            env: Vec::new(),
        };
        let f = self.lam_fun(&cx, 1, &body)?;
        let id = self.reserve();
        self.funs[id as usize] = Some(f);
        Ok(id)
    }

    /// Gives each collected canonical type not yet in `canon` its entry, and each applied
    /// member not yet in `applied` its function (after `define_all`).
    fn canonicals(&mut self) -> Result<(), LowerError> {
        let c = self.c;
        for (ty, k) in &c.canonical {
            if self.canon.iter().any(|k| k.ty == *ty) {
                continue;
            }
            let name = c.data_names.get(ty).ok_or_else(|| {
                LowerError::Internal(format!("canonical type {} has no name", ty.0.short()))
            })?;
            let fun = self.one_ary(k.fun, format!("canon%{name}"))?;
            self.canon.push(CanonInfo {
                ty: *ty,
                fun,
                via: k.generate_via.clone(),
            });
        }
        for m in &c.applied {
            if self.applied.contains_key(m) {
                continue;
            }
            let name = c.terms.get(m).map(|t| t.name.clone()).unwrap_or_default();
            let fun = self.one_ary(*m, format!("applied%{name}"))?;
            self.applied.insert(*m, fun);
        }
        Ok(())
    }

    /// A function without parameters that returns `body`'s value.
    fn body_fun(&mut self, cx: &DefCtx, body: &HCore) -> Result<Fun, LowerError> {
        let mut fb = FnBuilder::new(&cx.name, &cx.name, cx.origin);
        body_mark(&mut fb, cx, body);
        self.expr(&mut fb, cx, &mut Vec::new(), body, Cont::Tail)?;
        fb.finish()
    }

    /// Lowers the collected definitions and then `entry` as the program's entry function
    /// `name` (before reference counting).
    fn program(mut self, entry: &HDef, name: &str) -> Result<Program, LowerError> {
        self.declare();
        self.define_all()?;
        self.canonicals()?;
        let cx = DefCtx {
            group: None,
            origin: None,
            name: name.into(),
            nodes: Nodes::of_body(&entry.body),
            env: Vec::new(),
        };
        let f = self.body_fun(&cx, &entry.body)?;
        let id = self.reserve();
        self.funs[id as usize] = Some(f);
        // Clones requested by members, the entry, or other clones.
        self.define_clones()?;
        self.finish(id)
    }

    /// The function for a direct saturated call of member `m` at `inst` from code lowered
    /// under `cx.env`: a clone for its element classes, or `generic` (P4 spec §4.3). A new
    /// clone is only reserved here; `define_clones` lowers it.
    fn specialised(
        &mut self,
        cx: &DefCtx,
        m: (Hash, u32),
        inst: &[HTy],
        generic: FunId,
    ) -> Result<FunId, LowerError> {
        let Some(rel) = self.relevant.get(&m).filter(|r| !r.is_empty()) else {
            return Ok(generic);
        };
        // An unannotated definition's reference to itself is monomorphic (its batch scheme has
        // no variables, so `inst` is empty), yet it is at the definition's own variables: the
        // identity instantiation, so a clone's recursion finds the clone (generic code has an
        // empty `env`, so it stays generic). Only for the same member: another member of an
        // unannotated batch numbers its variables differently, so unannotated mutual
        // recursion goes through the generic functions (a known limitation; annotate to
        // specialise it).
        let identity: Vec<HTy>;
        let inst = if inst.is_empty() && cx.origin == Some(m) {
            identity = (0..cx.env.len() as u32).map(HTy::Gen).collect();
            &identity[..]
        } else {
            inst
        };
        let key: Vec<Elem> = rel
            .iter()
            .map(|&k| {
                inst.get(k as usize)
                    .map_or(Elem::Any, |t| Elem::class(t, &cx.env))
            })
            .collect();
        if key.iter().all(|e| *e == Elem::Any) {
            return Ok(generic);
        }
        if let Some(id) = self.clones.get(&(m, key.clone())) {
            return Ok(*id);
        }
        let n = self.clone_count.entry(m).or_default();
        if *n >= MAX_CLONES {
            return Ok(generic);
        }
        *n += 1;
        let sig =
            self.sigs.get(&generic).cloned().ok_or_else(|| {
                LowerError::Internal(format!("function {generic} has no signature"))
            })?;
        let id = self.reserve();
        self.sigs.insert(id, sig);
        self.clones.insert((m, key.clone()), id);
        self.pending.push((m, key, id));
        Ok(id)
    }

    /// Lowers every pending clone (P4 spec §4.3): member `m`'s body, as `define_all` lowers
    /// it, with its relevant scheme variables' classes in `env`. Lowering a clone may request
    /// more clones, which this lowers too.
    fn define_clones(&mut self) -> Result<(), LowerError> {
        let c = self.c;
        while let Some((m, key, id)) = self.pending.pop() {
            let member = c.terms.get(&m).ok_or_else(|| {
                LowerError::Internal(format!("a clone of the uncollected {}", m.0.short()))
            })?;
            let rel = self.relevant.get(&m).ok_or_else(|| {
                LowerError::Internal(format!(
                    "a clone of {} without relevant variables",
                    member.name
                ))
            })?;
            let mut env = vec![Elem::Any; spec::scheme_vars(c, m) as usize];
            for (&k, class) in rel.iter().zip(key) {
                *env.get_mut(k as usize).ok_or_else(|| {
                    LowerError::Internal(format!(
                        "{}: scheme variable {k} out of range",
                        member.name
                    ))
                })? = class;
            }
            let nodes = if c.expanded.contains(&m) {
                Nodes::Fixed(0)
            } else {
                Nodes::of_body(&member.def.body)
            };
            let cx = DefCtx {
                group: Some(m.0),
                origin: Some(m),
                name: member.name.clone(),
                nodes,
                env,
            };
            let Some(Lowered::Fun { arity, .. }) = self.known.get(&m).copied() else {
                return Err(LowerError::Internal(format!(
                    "a clone of the CAF {}",
                    member.name
                )));
            };
            let f = self.lam_fun(&cx, arity, &member.def.body)?;
            self.funs[id as usize] = Some(f);
        }
        Ok(())
    }

    fn finish(mut self, entry: FunId) -> Result<Program, LowerError> {
        // The interpreter calls a clause of n arguments through `%apply{n + 1}`.
        let ms: BTreeSet<u32> = self
            .effects
            .iter()
            .flat_map(|e| e.ops.iter().map(|(_, n)| n + 1))
            .collect();
        for m in ms {
            self.apply(m)?;
        }
        let funs = self
            .funs
            .into_iter()
            .enumerate()
            .map(|(i, f)| {
                f.ok_or_else(|| LowerError::Internal(format!("function {i} was never defined")))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let prelude = self.ctors.prelude.clone();
        let members = self.known.into_iter().collect();
        let ctor_canon = if self.canon.is_empty() {
            Vec::new()
        } else {
            let index: HashMap<(Hash, u32), u32> = self
                .canon
                .iter()
                .enumerate()
                .map(|(i, k)| (k.ty, i as u32))
                .collect();
            self.ctors
                .infos
                .iter()
                .map(|c| index.get(&c.ty).copied())
                .collect()
        };
        Ok(Program {
            ctors: self.ctors.infos,
            prelude,
            funs,
            globals: self.globals,
            code_refs: self.code_refs,
            entry,
            members,
            effects: self.effects,
            applies: self.applies,
            canon: self.canon,
            ctor_canon,
            applied: self.applied,
        })
    }

    /// The id of the user effect `h`, adding it to the program's effects if it is new.
    fn effect_id(&mut self, h: &Hash) -> Result<EffectId, LowerError> {
        if let Some(id) = self.effect_ids.get(h) {
            return Ok(*id);
        }
        let (name, ops) = self.c.effects.get(h).cloned().ok_or_else(|| {
            LowerError::Internal(format!("effect {} was not collected", h.short()))
        })?;
        let id = self.effects.len() as EffectId;
        self.effects.push(EffectInfo {
            hash: *h,
            name,
            ops,
        });
        self.effect_ids.insert(*h, id);
        Ok(id)
    }

    /// The argument count n of operation `index` of `effect`.
    fn op_arity(&self, effect: EffectId, index: u32) -> Result<u32, LowerError> {
        self.effects[effect as usize]
            .ops
            .get(index as usize)
            .map(|o| o.1)
            .ok_or_else(|| LowerError::Internal(format!("operation {index} is out of range")))
    }

    /// `%apply{m}` (memoized): parameters `[clo, x1 … xm]`; it applies `clo` to x1 … xm in
    /// turn. It belongs to no definition.
    fn apply(&mut self, m: u32) -> Result<FunId, LowerError> {
        if let Some(id) = self.applies.get(&m) {
            return Ok(*id);
        }
        let id = self.reserve();
        self.applies.insert(m, id);
        let mut fb = FnBuilder::new(&format!("%apply{m}"), "", None);
        let mut v = fb.param();
        let xs: Vec<Var> = (0..m).map(|_| fb.param()).collect();
        let (last, init) = xs
            .split_last()
            .ok_or_else(|| LowerError::Internal("%apply0".into()))?;
        for x in init {
            v = fb.emit(Op::CallClosure { clo: v, arg: *x });
        }
        fb.terminate(Term::TailCallClosure { clo: v, arg: *last });
        self.funs[id as usize] = Some(fb.finish()?);
        Ok(id)
    }

    pub(crate) fn value(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        e: &HCore,
    ) -> Result<Var, LowerError> {
        Ok(self
            .expr(fb, cx, scope, e, Cont::Value)?
            .expect("value position yields a variable"))
    }

    fn values(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        es: &[&HCore],
    ) -> Result<Vec<Var>, LowerError> {
        es.iter().map(|e| self.value(fb, cx, scope, e)).collect()
    }

    /// Lowers `e`, delivering its value to `cont`. Returns `Some` only for `Cont::Value`. What
    /// it emits has `e`'s origin (except what its subexpressions emit), and every expression
    /// is marked where it begins (so a breakpoint can name any path); stepping stops only at
    /// the marks of `SourceMap::is_stop` nodes.
    pub(crate) fn expr(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        e: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        let node = cx.nodes.of(e);
        let saved = fb.set_origin(node);
        mark(fb, cx, e);
        let r = self.expr_node(fb, cx, scope, e, cont);
        fb.set_origin(saved);
        r
    }

    fn expr_node(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        e: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        match e {
            HCore::Lit(l) => {
                let v = fb.emit(Op::Const(constant(l)));
                Ok(deliver(fb, v, cont))
            }
            HCore::Var { index, .. } => {
                let b = lookup_bound(scope, *index)?;
                let v = match b.code {
                    None => b.var,
                    Some((f, n)) => remake(fb, f, b.var, n),
                };
                Ok(deliver(fb, v, cont))
            }
            HCore::Ctor {
                ty, index, args, ..
            } => {
                let id = self.ctors.id(ty, *index)?;
                let v = if args.is_empty() {
                    fb.emit(Op::Const(Const::Ctor(id)))
                } else {
                    let args: Vec<&HCore> = args.iter().collect();
                    let fields = self.values(fb, cx, scope, &args)?;
                    fb.emit(Op::Alloc { ctor: id, fields })
                };
                Ok(deliver(fb, v, cont))
            }
            HCore::App(..) | HCore::Ref { .. } | HCore::Builtin { .. } | HCore::Op { .. } => {
                self.app(fb, cx, scope, e, cont)
            }
            HCore::Lam { .. } => {
                let v = self.closure(fb, cx, scope, e)?;
                Ok(deliver(fb, v, cont))
            }
            HCore::Let { value, body, .. } => {
                let v = self.value(fb, cx, scope, value)?;
                bind(fb, scope, v, cx.nodes.site(e, 0, 0));
                let r = self.expr(fb, cx, scope, body, cont);
                scope.pop();
                r
            }
            HCore::If(c, t, f) => {
                let cv = self.value(fb, cx, scope, c)?;
                let (tb, _) = fb.block(0);
                let (eb, _) = fb.block(0);
                fb.terminate(Term::SwitchInt {
                    scrut: cv,
                    arms: vec![(1, tb)],
                    default: eb,
                });
                let (bcont, join) = branch_cont(fb, cont);
                fb.switch_to(tb);
                self.expr(fb, cx, scope, t, bcont)?;
                fb.switch_to(eb);
                self.expr(fb, cx, scope, f, bcont)?;
                Ok(join.map(|(j, v)| {
                    fb.switch_to(j);
                    v
                }))
            }
            HCore::Match { .. } => self.match_expr(fb, cx, scope, e, cont),
            HCore::Quote(b) => {
                if !self.opts.allow_quote {
                    return Err(LowerError::QuoteAtRuntime {
                        def: cx.name.clone(),
                    });
                }
                let v = self.quote(fb, cx, scope, b)?;
                Ok(deliver(fb, v, cont))
            }
            // Expansion replaces every top-level splice before lowering; meeting one here means
            // the definition was not expanded.
            HCore::Splice(_) => Err(LowerError::Unsupported {
                what: "splice",
                def: cx.name.clone(),
            }),
            // `expr` has set the origin to the hole, so its fault's path is the hole's (TH1).
            HCore::Hole { name, index } => {
                let label = alang_syntax::hole_label(name.as_deref(), *index);
                let m = fb.emit(Op::Const(Const::Str(label)));
                let v = fb.emit(Op::prim(Prim::Hole, vec![m]));
                Ok(deliver(fb, v, cont))
            }
            HCore::LetRec { binds, body } => {
                let n = binds.len() as u32;
                // The group's outer free variables, as indices into `scope`: a value's indices
                // below `n` are the members.
                let mut free = BTreeSet::new();
                for b in binds {
                    free.extend(
                        free_vars(&b.value)
                            .into_iter()
                            .filter_map(|i| i.checked_sub(n)),
                    );
                }
                let ncap = free.len() as u32;
                let group = Group {
                    node: e,
                    ids: binds.iter().map(|_| self.reserve()).collect(),
                    free,
                };
                for (j, b) in binds.iter().enumerate() {
                    self.member(cx, scope, &group, j, &b.value)?;
                }
                // Every group closure holds the captures only, never a member, so no cycle.
                let captured: Vec<Var> = group
                    .free
                    .iter()
                    .map(|i| lookup_bound(scope, *i).map(|b| b.var))
                    .collect::<Result<_, _>>()?;
                // The members' lambdas are evaluated (their closures built) here.
                for b in binds {
                    mark(fb, cx, &b.value);
                }
                let first = *group
                    .ids
                    .first()
                    .ok_or_else(|| LowerError::Internal("an empty letrec".into()))?;
                let env = fb.emit(Op::MakeClosure {
                    fun: first,
                    captured,
                });
                // The member sites get no binder (`env` is a closure of the first member only):
                // the debugger re-makes each member from `env` (`Fun::members`).
                for (j, id) in group.ids.iter().enumerate() {
                    let site = cx.nodes.site(e, 0, j as u32);
                    fb.bind_member(env, site, *id);
                    scope.push(Bound {
                        var: env,
                        site,
                        code: Some((*id, ncap)),
                    });
                }
                let r = self.expr(fb, cx, scope, body, cont);
                scope.truncate(scope.len() - binds.len());
                r
            }
            HCore::Handle {
                effect,
                body,
                clauses,
                ret,
                ..
            } => {
                let effect = self.effect_id(effect)?;
                let body = self.thunk(fb, cx, scope, body)?;
                // Each clause's lambda is evaluated (its closure built) here.
                let clauses = clauses
                    .iter()
                    .map(|c| {
                        mark(fb, cx, c);
                        self.closure(fb, cx, scope, c)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let ret = ret
                    .as_deref()
                    .map(|r| {
                        mark(fb, cx, r);
                        self.closure(fb, cx, scope, r)
                    })
                    .transpose()?;
                let v = fb.emit(Op::Handle {
                    effect,
                    body,
                    clauses,
                    ret,
                });
                Ok(deliver(fb, v, cont))
            }
        }
    }

    /// The `(group, index)` a term reference names.
    fn term_key(cx: &DefCtx, t: &TermRef) -> Result<(Hash, u32), LowerError> {
        Ok(match t {
            TermRef::Def { group, index } => (*group, *index),
            TermRef::Local(i) => (
                cx.group.ok_or_else(|| {
                    LowerError::Internal("a group-local reference outside a group".into())
                })?,
                *i,
            ),
        })
    }

    pub(crate) fn lookup_var(&self, scope: &[Bound], index: u32) -> Result<Var, LowerError> {
        lookup(scope, index)
    }

    /// The `code_refs` index of `r`, adding it if it is new.
    fn code_ref(&mut self, r: CodeRef) -> u32 {
        let k = match self.code_refs.iter().position(|x| *x == r) {
            Some(k) => k,
            None => {
                self.code_refs.push(r);
                self.code_refs.len() - 1
            }
        };
        k as u32
    }

    /// A code reference to the definition `t` names.
    pub(crate) fn term_code_ref(&mut self, cx: &DefCtx, t: &TermRef) -> Result<u32, LowerError> {
        let def = Self::term_key(cx, t)?;
        let name = match self.c.terms.get(&def) {
            Some(m) => m.name.clone(),
            // A member of the program being extended, which need not be collected again.
            None => match self.known.get(&def) {
                Some(Lowered::Fun { id, .. }) => self.sigs[id].0.clone(),
                Some(Lowered::Caf(g)) => self.globals[*g as usize].name.clone(),
                None => {
                    return Err(LowerError::Internal(format!(
                        "definition {}/{} was not collected",
                        def.0.short(),
                        def.1
                    )));
                }
            },
        };
        Ok(self.code_ref(CodeRef::Term { def, name }))
    }

    /// A code reference to constructor `index` of `ty`.
    pub(crate) fn ctor_code_ref(&mut self, ty: &TyRef, index: u32) -> Result<u32, LowerError> {
        let TyRef::Data {
            group,
            index: member,
        } = ty
        else {
            return Err(LowerError::Internal(format!(
                "a constructor of the non-data type {ty:?}"
            )));
        };
        let rel = &self
            .c
            .data
            .get(group)
            .and_then(|g| g.get(*member as usize))
            .and_then(|d| d.ctors.get(index as usize))
            .ok_or_else(|| LowerError::Internal("a quoted constructor was not collected".into()))?
            .name;
        // The environment's name: the hashed one is relative to the type's namespace.
        let ty_name = self.c.data_names.get(&(*group, *member)).ok_or_else(|| {
            LowerError::Internal("a quoted constructor's type has no name".into())
        })?;
        let name = alang_store::ctor_namer(ty_name)(rel);
        Ok(self.code_ref(CodeRef::Ctor {
            ty: (*group, *member),
            index,
            name,
        }))
    }

    fn known_of(&self, cx: &DefCtx, t: &TermRef) -> Result<Lowered, LowerError> {
        let key = Self::term_key(cx, t)?;
        self.known.get(&key).copied().ok_or_else(|| {
            LowerError::Internal(format!(
                "definition {}/{} was not collected",
                key.0.short(),
                key.1
            ))
        })
    }

    /// An application spine `head a1 … an`. Known functions and builtins are called directly
    /// with their full arity: fewer arguments build a curry wrapper's closure, and more call the
    /// result as a closure.
    fn app(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        e: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        let mut args: Vec<&HCore> = Vec::new();
        let mut head = e;
        while let HCore::App(f, a) = head {
            args.push(a);
            head = f;
            // The spine's inner applications (`e` itself is marked by `expr`) begin where the
            // spine does.
            if matches!(head, HCore::App(..)) {
                mark(fb, cx, head);
            }
        }
        args.reverse();
        let mut rest: &[&HCore] = &args;
        // A `letrec` member's call is direct: its function, with the group closure as its
        // environment (LR1).
        let member = match head {
            HCore::Var { index, .. } => {
                let b = lookup_bound(scope, *index)?;
                b.code.map(|(f, _)| (f, b.var))
            }
            _ => None,
        };
        // A head lowered as a value is marked by `expr`; a callee's (a `letrec` member's too)
        // begins here (when `e` is the bare head, `expr` already marked it, and
        // `FnBuilder::mark` merges the two).
        if member.is_some()
            || matches!(
                head,
                HCore::Ref { .. } | HCore::Builtin { .. } | HCore::Op { .. }
            )
        {
            mark(fb, cx, head);
        }
        let (callee, arity, head_value) = if let Some((f, env)) = member {
            let a0 = args
                .first()
                .ok_or_else(|| LowerError::Internal("a letrec member applied to nothing".into()))?;
            let a0 = self.value(fb, cx, scope, a0)?;
            rest = &args[1..];
            if rest.is_empty() && matches!(cont, Cont::Tail) {
                fb.terminate(Term::TailCall {
                    fun: f,
                    args: vec![env, a0],
                });
                return Ok(None);
            }
            let v = fb.emit(Op::Call {
                fun: f,
                args: vec![env, a0],
            });
            (None, 0, Some(v))
        } else {
            match head {
                HCore::Ref { target, inst } => match self.known_of(cx, target)? {
                    Lowered::Fun { id, arity } => {
                        // A direct saturated call may use a clone (P4); a partial application
                        // (its curry wrapper) stays generic.
                        let id = if self.opts.specialize && args.len() >= arity {
                            self.specialised(cx, Self::term_key(cx, target)?, inst, id)?
                        } else {
                            id
                        };
                        (Some(Callee::Fun(id)), arity, None)
                    }
                    Lowered::Caf(g) => (None, 0, Some(fb.emit(Op::Global(g)))),
                },
                HCore::Builtin { name, inst } => {
                    let p = Prim::of(name)
                        .ok_or_else(|| LowerError::Internal(format!("unknown builtin `{name}`")))?;
                    (
                        Some(Callee::Prim(p, Elem::of(p, inst, &cx.env))),
                        p.arity(),
                        None,
                    )
                }
                HCore::Op { effect, index, .. } => {
                    let e = self.effect_id(effect)?;
                    let n = self.op_arity(e, *index)?;
                    (Some(Callee::Op(e, *index)), (n as usize).max(1), None)
                }
                _ => (None, 0, Some(self.value(fb, cx, scope, head)?)),
            }
        };
        let mut v = match (callee, head_value) {
            (Some(callee), _) => {
                if args.len() < arity {
                    let vals = self.values(fb, cx, scope, &args)?;
                    let w = self.wrapper(callee, vals.len())?;
                    let v = fb.emit(Op::MakeClosure {
                        fun: w,
                        captured: vals,
                    });
                    return Ok(deliver(fb, v, cont));
                }
                let vals = self.values(fb, cx, scope, &args[..arity])?;
                rest = &args[arity..];
                match callee {
                    Callee::Fun(id) if rest.is_empty() && matches!(cont, Cont::Tail) => {
                        fb.terminate(Term::TailCall {
                            fun: id,
                            args: vals,
                        });
                        return Ok(None);
                    }
                    Callee::Fun(id) => fb.emit(Op::Call {
                        fun: id,
                        args: vals,
                    }),
                    Callee::Prim(p, elem) => fb.emit(Op::Prim {
                        prim: p,
                        args: vals,
                        elem,
                    }),
                    Callee::Op(effect, index) => {
                        let args = self.perform_args(effect, index, vals)?;
                        fb.emit(Op::Perform {
                            effect,
                            index,
                            args,
                        })
                    }
                }
            }
            (None, Some(v)) => v,
            (None, None) => {
                return Err(LowerError::Internal("an application without a head".into()));
            }
        };
        for (i, a) in rest.iter().enumerate() {
            let av = self.value(fb, cx, scope, a)?;
            if i + 1 == rest.len() && matches!(cont, Cont::Tail) {
                fb.terminate(Term::TailCallClosure { clo: v, arg: av });
                return Ok(None);
            }
            v = fb.emit(Op::CallClosure { clo: v, arg: av });
        }
        Ok(deliver(fb, v, cont))
    }

    /// `W(callee, k)`: the closure function for `callee` with its first `k` arguments captured.
    /// Given one more argument it calls `callee` (when that completes it) or returns the closure
    /// of `W(callee, k + 1)`.
    fn wrapper(&mut self, callee: Callee, k: usize) -> Result<FunId, LowerError> {
        // A primitive's wrappers are shared by every use, so they carry no element type (P3).
        let callee = match callee {
            Callee::Prim(p, _) => Callee::Prim(p, Elem::Any),
            c => c,
        };
        if let Some(id) = self.wrappers.get(&(callee, k)) {
            return Ok(*id);
        }
        let id = self.reserve();
        self.wrappers.insert((callee, k), id);
        // A definition's wrappers belong to it; a primitive's belong to no definition.
        let (name, def, origin, arity) = match callee {
            Callee::Fun(f) => {
                let (name, origin, arity) = self.sigs[&f].clone();
                (name.clone(), name, origin, arity)
            }
            Callee::Prim(p, _) => (p.name().to_string(), String::new(), None, p.arity()),
            Callee::Op(e, i) => {
                let info = &self.effects[e as usize];
                let (op, n) = &info.ops[i as usize];
                let name = format!("{}.{op}", info.name);
                (name, String::new(), None, (*n as usize).max(1))
            }
        };
        let mut fb = FnBuilder::new(&format!("{name}/curry{k}"), &def, origin);
        let env = fb.param();
        let x = fb.param();
        let mut args: Vec<Var> = (0..k)
            .map(|i| {
                fb.emit(Op::Field {
                    obj: env,
                    index: i as u32,
                })
            })
            .collect();
        args.push(x);
        if k + 1 == arity {
            match callee {
                Callee::Fun(f) => fb.terminate(Term::TailCall { fun: f, args }),
                Callee::Prim(p, _) => {
                    let v = fb.emit(Op::prim(p, args));
                    fb.terminate(Term::Ret(v));
                }
                Callee::Op(effect, index) => {
                    let args = self.perform_args(effect, index, args)?;
                    let v = fb.emit(Op::Perform {
                        effect,
                        index,
                        args,
                    });
                    fb.terminate(Term::Ret(v));
                }
            }
        } else {
            let next = self.wrapper(callee, k + 1)?;
            let v = fb.emit(Op::MakeClosure {
                fun: next,
                captured: args,
            });
            fb.terminate(Term::Ret(v));
        }
        self.funs[id as usize] = Some(fb.finish()?);
        Ok(id)
    }

    /// A saturated operation's `Perform` arguments: none for a zero-argument operation, whose
    /// one (`Unit`) argument is dropped.
    fn perform_args(
        &self,
        effect: EffectId,
        index: u32,
        args: Vec<Var>,
    ) -> Result<Vec<Var>, LowerError> {
        Ok(if self.op_arity(effect, index)? == 0 {
            Vec::new()
        } else {
            args
        })
    }

    /// Closure conversion. A lambda becomes a function of (closure, argument) whose captured
    /// variables are the lambda's free variables, in increasing de Bruijn order.
    fn closure(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &[Bound],
        lam: &HCore,
    ) -> Result<Var, LowerError> {
        let HCore::Lam { body, .. } = lam else {
            return Err(LowerError::Internal("closure of a non-lambda".into()));
        };
        self.closure_of(fb, cx, scope, free_vars(lam), body, Some(lam))
    }

    /// A thunk of `body` (a `handle`'s body): a closure, as of a lambda around `body`, whose
    /// function ignores its argument. The argument binds nothing, so `body`'s de Bruijn
    /// indices are unchanged.
    fn thunk(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &[Bound],
        body: &HCore,
    ) -> Result<Var, LowerError> {
        self.closure_of(fb, cx, scope, free_vars(body), body, None)
    }

    /// The closure of a function of (closure, argument) that captures `free` (indices into
    /// `scope`) and evaluates `body`, with the argument bound to `lam`'s binder (none for a
    /// thunk).
    fn closure_of(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &[Bound],
        free: BTreeSet<u32>,
        body: &HCore,
        lam: Option<&HCore>,
    ) -> Result<Var, LowerError> {
        // A captured `letrec` member is its group closure, and keeps its `code`.
        let captured: Vec<Var> = free
            .iter()
            .map(|i| lookup_bound(scope, *i).map(|b| b.var))
            .collect::<Result<_, _>>()?;
        self.lambdas += 1;
        let id = self.reserve();
        let mut inner = FnBuilder::new(
            &format!("{}/fn{}", cx.name, self.lambdas),
            &cx.name,
            cx.origin,
        );
        let env = inner.param();
        let x = inner.param();
        // The captures are loaded for the body.
        inner.set_origin(cx.nodes.of(body));
        let mut iscope = load_captures(&mut inner, env, scope, &free, &free)?;
        if let Some(lam) = lam {
            bind(&mut inner, &mut iscope, x, cx.nodes.site(lam, 0, 0));
        }
        body_mark(&mut inner, cx, body);
        self.expr(&mut inner, cx, &mut iscope, body, Cont::Tail)?;
        self.funs[id as usize] = Some(inner.finish()?);
        Ok(fb.emit(Op::MakeClosure { fun: id, captured }))
    }

    /// `F_j` of a `letrec` (LR1): a function of (env, x), where `env` is any closure of the
    /// group. Its body sees the group's members over `env`, and `x` bound to the lambda `lam`'s
    /// parameter.
    fn member(
        &mut self,
        cx: &DefCtx,
        scope: &[Bound],
        group: &Group,
        j: usize,
        lam: &HCore,
    ) -> Result<(), LowerError> {
        let HCore::Lam { body, .. } = lam else {
            return Err(LowerError::Internal(
                "a letrec member that is not a lambda".into(),
            ));
        };
        self.lambdas += 1;
        let mut inner = FnBuilder::new(
            &format!("{}/rec{}", cx.name, self.lambdas),
            &cx.name,
            cx.origin,
        );
        let env = inner.param();
        let x = inner.param();
        // The captures are loaded for the body.
        inner.set_origin(cx.nodes.of(body));
        // Only the captures this member uses are loaded: the rest would cost an Inc/Dec pair
        // on every call.
        let n = group.ids.len() as u32;
        let used: BTreeSet<u32> = free_vars(lam)
            .into_iter()
            .filter_map(|i| i.checked_sub(n))
            .collect();
        let mut iscope = load_captures(&mut inner, env, scope, &group.free, &used)?;
        let ncap = group.free.len() as u32;
        // The member sites are re-made from `env` (see the `LetRec` arm).
        for (m, id) in group.ids.iter().enumerate() {
            let site = cx.nodes.site(group.node, 0, m as u32);
            inner.bind_member(env, site, *id);
            iscope.push(Bound {
                var: env,
                site,
                code: Some((*id, ncap)),
            });
        }
        bind(&mut inner, &mut iscope, x, cx.nodes.site(lam, 0, 0));
        body_mark(&mut inner, cx, body);
        self.expr(&mut inner, cx, &mut iscope, body, Cont::Tail)?;
        self.funs[group.ids[j] as usize] = Some(inner.finish()?);
        Ok(())
    }
}

/// A `letrec` group being lowered (LR1).
struct Group<'e> {
    /// The `letrec` node.
    node: &'e HCore,
    /// The members' functions.
    ids: Vec<FunId>,
    /// The outer variables every group closure holds, as indices into the enclosing scope, in
    /// field order.
    free: BTreeSet<u32>,
}

/// The scope of a closure function whose `env` holds `free` (indices into `scope`, in field
/// order): each index in `used` (a subset of `free`) resolves to the field holding it, loaded
/// here; every other slot is absent. A captured `letrec` member keeps its `code`, and is
/// re-made by the debugger (see the `LetRec` arm).
fn load_captures(
    inner: &mut FnBuilder,
    env: Var,
    scope: &[Bound],
    free: &BTreeSet<u32>,
    used: &BTreeSet<u32>,
) -> Result<Vec<Bound>, LowerError> {
    let depth = free.iter().next_back().map_or(0, |m| *m as usize + 1);
    let mut iscope = vec![Bound::ABSENT; depth];
    for (k, i) in free.iter().enumerate() {
        if !used.contains(i) {
            continue;
        }
        let outer = lookup_bound(scope, *i)?;
        let var = inner.emit(Op::Field {
            obj: env,
            index: k as u32,
        });
        match outer.code {
            None => inner.bind(var, outer.site),
            Some((f, _)) => inner.bind_member(var, outer.site, f),
        }
        iscope[depth - 1 - *i as usize] = Bound {
            var,
            site: outer.site,
            code: outer.code,
        };
    }
    Ok(iscope)
}
