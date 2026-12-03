//! Source maps (debugger spec §2): each HIR node of a member's body, paired with the surface
//! expression it came from, by walking the re-parsed stored source and the HIR in lockstep.
//! Nothing here is stored or hashed.

use alang_syntax::{
    AstPath, Diagnostic, Expr, Form, Handle, Lit, Name, Pattern, Sexpr, TopLevel, last_segment,
    parse_eval, parse_forms, prop_name,
};
use alang_types::elaborate_refines;

use crate::codebase::Codebase;
use crate::db::{Kind, MemberRef, internal, member};
use crate::hash::Hash;
use crate::hir::{Binder, HCore, HDef, NO_NODE, NodeId, pattern_binders};
use crate::props::with_self;
use crate::view::member_name;

/// How long `text` lets a node's source get, in columns.
const TEXT_WIDTH: usize = 40;

/// One step from a surface expression to a child, named as its path segment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Seg {
    Head,
    Arg(u32),
    FnBody,
    Bind(u32),
    LetBody,
    Cond,
    Then,
    Else,
    Scrutinee,
    /// `arm[i]/rhs`.
    Rhs(u32),
    /// A `the`'s expression.
    Expr,
    Quoted,
    Spliced,
    /// A `handle`'s body.
    Handled,
    /// `clause[i]/clause-body`: the body of a `handle`'s operation clause `i` (source order).
    Clause(u32),
    /// `return/clause-body`: the body of a `handle`'s return clause.
    Ret,
}

/// The operation names of stored effects. `SourceMap::build` needs them to pair a `handle`'s
/// HIR clauses (in operation order) with its source clauses (in source order): the HIR holds
/// only the effect's hash, and nothing hashed may record the source order.
pub trait EffectOps {
    /// The operations of effect `effect`, in operation order, named relative to the effect's
    /// namespace (as `HOp.name`, always one segment). An `Err` says why they can't be had: no
    /// such group, a group that is not an effect, or one that does not decode.
    fn op_names(&self, effect: &Hash) -> Result<Vec<String>, Diagnostic>;
}

impl EffectOps for Codebase {
    fn op_names(&self, effect: &Hash) -> Result<Vec<String>, Diagnostic> {
        let (_, ops) = self.effect_ops(effect)?;
        Ok(ops.into_iter().map(|(name, _)| name).collect())
    }
}

/// An `EffectOps` that knows no effect, for this module's tests: maps of code built without a
/// codebase. Every lookup is an `Err`.
#[cfg(test)]
struct NoEffects;

#[cfg(test)]
impl EffectOps for NoEffects {
    fn op_names(&self, effect: &Hash) -> Result<Vec<String>, Diagnostic> {
        Err(internal(format!(
            "no effects are available to look up #{}",
            effect.short()
        )))
    }
}

/// A surface expression reached by the walk: its parent's index (`NO_PARENT` for the root)
/// and the step from there.
#[derive(Debug, Clone, Copy)]
struct Surf {
    parent: u32,
    seg: Seg,
}

const NO_PARENT: u32 = u32::MAX;

/// The steps from `with_self`'s wrapper to the property body it wraps.
const WRAPPED_BODY: [Seg; 2] = [Seg::FnBody, Seg::LetBody];
/// The steps from a program edge's `(handler (fn () e))` to `e` (`EvalContext::check_edge_expr`).
const EDGE_BODY: [Seg; 2] = [Seg::Arg(0), Seg::FnBody];

#[derive(Debug, Clone)]
struct NodeInfo {
    /// The surface expression the node came from (an index into `SourceMap.surf`).
    surf: u32,
    parent: NodeId,
    /// Binders this node's parent adds for it (HIR push order), with their source names.
    enters: Vec<(Binder, String)>,
    stop: bool,
    /// Whether the node is evaluated when its code runs: not quoted code (a stage-0 `splice`
    /// inside a quotation is, where the quotation is built).
    runs: bool,
}

/// Each HIR node of one body (by `NodeId`) paired with its surface expression, path, the binders
/// in scope and whether it is a stop.
#[derive(Debug, Clone)]
pub struct SourceMap {
    /// Who the nodes belong to, for `location`: a term name, `Name#short`, or `expr`.
    name: String,
    /// The steps from `root` to the user's expression when `root` wraps it: a spec property
    /// wrapped by `with_self` (`WRAPPED_BODY`, see `build_property`) or an evaluated expression
    /// run inside an edge handler (`EDGE_BODY`, see `for_expr`).
    wrapped: Option<&'static [Seg]>,
    /// For a guarded property (V6 A3), the surface entry its guard's nodes have: a twin of
    /// BODY's (the same steps, so they navigate and probe as BODY), reported at the root.
    guard: Option<u32>,
    root_path: AstPath,
    /// The walked surface expression (a def's body, a property's elaboration, an eval expr).
    root: Expr,
    /// The surface expressions the nodes came from; paths and expressions are rebuilt from
    /// these on demand, so a deep body costs memory linear in its size.
    surf: Vec<Surf>,
    nodes: Vec<NodeInfo>,
    /// The first node under the root's leading lambdas: the body of the function they make
    /// (node 0 when the root is not a lambda), where lowering puts the body mark.
    body: NodeId,
    /// Whether the root is a stage-0 `splice`: such a definition runs its expansion, lowered
    /// without node marks, so no node below the root has a place to stop.
    spliced: bool,
}

/// What a pending HIR node is paired with.
enum Item<'a> {
    Expr(&'a Expr),
    /// The application of `args[k-1]` in the spine `(f args…)` (`k` = 1 and no `args` for `(f)`).
    Spine {
        f: &'a Expr,
        args: &'a [Expr],
        k: usize,
    },
    /// The `unit` argument of `(f)`.
    Unit,
    /// Lambda `i` of `(fn ps body)` (`(fn () body)` has one, binding `_`).
    Lams {
        ps: &'a [Name],
        body: &'a Expr,
        i: usize,
    },
    /// Lambda `i` of a handler clause's chain (H6): `names` are the clause's binders (the
    /// arguments, then the resumption; the return clause's one binder), and `body` is at `seg`
    /// from the `handle`. The lambdas are at the `handle`'s own path, as a `fn`'s are at the
    /// `fn`'s.
    Clause {
        names: Vec<&'a str>,
        body: &'a Expr,
        seg: Seg,
        i: usize,
    },
    /// Let `i` of `(let bs body)`.
    Lets {
        bs: &'a [(Name, Expr)],
        body: &'a Expr,
        i: usize,
    },
}

struct Work<'a> {
    h: &'a HCore,
    item: Item<'a>,
    surf: u32,
    parent: NodeId,
    enters: Vec<(Binder, String)>,
    /// Whether this node is the function of an application node.
    fun_pos: bool,
    /// Quote depth minus splice depth: code above 0 is quoted, so it never runs.
    stage: i32,
}

impl<'a> Work<'a> {
    fn new(h: &'a HCore, item: Item<'a>, surf: u32, parent: NodeId) -> Self {
        Work {
            h,
            item,
            surf,
            parent,
            enters: Vec::new(),
            fun_pos: false,
            stage: 0,
        }
    }
}

fn surface_kind(item: &Item) -> &'static str {
    match item {
        Item::Expr(e) => match e {
            Expr::Lit(_) => "a literal",
            Expr::Var(_) => "a variable",
            Expr::Ctor(..) => "a constructor",
            Expr::App(..) => "an application",
            Expr::Fn(..) => "a fn",
            Expr::Let(..) => "a let",
            Expr::If(..) => "an if",
            Expr::Match(..) => "a match",
            Expr::The(..) => "a the",
            Expr::Quote(_) => "a quote",
            Expr::Splice(_) => "a splice",
            Expr::Handle(_) => "a handle",
            Expr::LetRec(_) => "a letrec",
        },
        Item::Spine { .. } => "an application",
        Item::Unit => "the unit argument of an application",
        Item::Lams { .. } => "a fn",
        Item::Clause { .. } => "a handler clause",
        Item::Lets { .. } => "a let",
    }
}

fn hir_kind(h: &HCore) -> &'static str {
    match h {
        HCore::Lit(_) => "a literal",
        HCore::Var { .. } => "a variable",
        HCore::Ref { .. } => "a reference",
        HCore::Builtin { .. } => "a built-in",
        HCore::Ctor { .. } => "a constructor",
        HCore::App(..) => "an application",
        HCore::Lam { .. } => "a lambda",
        HCore::Let { .. } => "a let",
        HCore::LetRec { .. } => "a letrec",
        HCore::If(..) => "an if",
        HCore::Match { .. } => "a match",
        HCore::Quote(_) => "a quote",
        HCore::Splice(_) => "a splice",
        HCore::Op { .. } => "an operation",
        HCore::Handle { .. } => "a handle",
    }
}

/// The variables pattern `p` binds, left to right.
fn pattern_vars(p: &Pattern) -> Vec<&str> {
    let mut out = Vec::new();
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::Var(n) => out.push(n.as_str()),
            Pattern::Ctor(_, ps) => stack.extend(ps.iter().rev()),
            Pattern::Wild | Pattern::Lit(_) => {}
        }
    }
    out
}

/// The child of `e` that `seg` steps to.
fn step(e: &Expr, seg: Seg) -> Option<&Expr> {
    Some(match (e, seg) {
        (Expr::App(f, _), Seg::Head) => f,
        (Expr::App(_, args) | Expr::Ctor(_, args), Seg::Arg(i)) => args.get(i as usize)?,
        (Expr::Fn(_, b), Seg::FnBody) => b,
        (Expr::Let(bs, _), Seg::Bind(i)) => &bs.get(i as usize)?.1,
        (Expr::Let(_, b), Seg::LetBody) => b,
        (Expr::If(c, _, _), Seg::Cond) => c,
        (Expr::If(_, t, _), Seg::Then) => t,
        (Expr::If(_, _, e), Seg::Else) => e,
        (Expr::Match(s, _), Seg::Scrutinee) => s,
        (Expr::Match(_, arms), Seg::Rhs(i)) => &arms.get(i as usize)?.rhs,
        (Expr::The(_, e), Seg::Expr) => e,
        (Expr::Quote(e), Seg::Quoted) => e,
        (Expr::Splice(e), Seg::Spliced) => e,
        (Expr::Handle(h), Seg::Handled) => &h.body,
        (Expr::Handle(h), Seg::Clause(i)) => &h.clauses.get(i as usize)?.body,
        (Expr::Handle(h), Seg::Ret) => &h.ret.as_ref()?.body,
        (Expr::LetRec(lr), Seg::Bind(i)) => &lr.binds.get(i as usize)?.value,
        (Expr::LetRec(lr), Seg::LetBody) => &lr.body,
        _ => return None,
    })
}

/// `step`, for changing the child.
fn step_mut(e: &mut Expr, seg: Seg) -> Option<&mut Expr> {
    Some(match (e, seg) {
        (Expr::App(f, _), Seg::Head) => f,
        (Expr::App(_, args) | Expr::Ctor(_, args), Seg::Arg(i)) => args.get_mut(i as usize)?,
        (Expr::Fn(_, b), Seg::FnBody) => b,
        (Expr::Let(bs, _), Seg::Bind(i)) => &mut bs.get_mut(i as usize)?.1,
        (Expr::Let(_, b), Seg::LetBody) => b,
        (Expr::If(c, _, _), Seg::Cond) => c,
        (Expr::If(_, t, _), Seg::Then) => t,
        (Expr::If(_, _, e), Seg::Else) => e,
        (Expr::Match(s, _), Seg::Scrutinee) => s,
        (Expr::Match(_, arms), Seg::Rhs(i)) => &mut arms.get_mut(i as usize)?.rhs,
        (Expr::The(_, e), Seg::Expr) => e,
        (Expr::Quote(e), Seg::Quoted) => e,
        (Expr::Splice(e), Seg::Spliced) => e,
        (Expr::Handle(h), Seg::Handled) => &mut h.body,
        (Expr::Handle(h), Seg::Clause(i)) => &mut h.clauses.get_mut(i as usize)?.body,
        (Expr::Handle(h), Seg::Ret) => &mut h.ret.as_mut()?.body,
        (Expr::LetRec(lr), Seg::Bind(i)) => &mut lr.binds.get_mut(i as usize)?.value,
        (Expr::LetRec(lr), Seg::LetBody) => &mut lr.body,
        _ => return None,
    })
}

/// Replaces the expression `steps` lead to from `e` with `f` of it. False when they lead
/// nowhere.
pub(crate) fn replace_at(e: &mut Expr, steps: &[Seg], f: impl FnOnce(Expr) -> Expr) -> bool {
    let mut cur = e;
    for &seg in steps {
        match step_mut(cur, seg) {
            Some(c) => cur = c,
            None => return false,
        }
    }
    let old = std::mem::replace(cur, Expr::Lit(Lit::Unit));
    *cur = f(old);
    true
}

/// The path `steps` lead to from `root`.
pub(crate) fn path_at(root: AstPath, steps: &[Seg]) -> AstPath {
    steps.iter().fold(root, |p, s| apply(p, *s))
}

fn apply(p: AstPath, seg: Seg) -> AstPath {
    match seg {
        Seg::Head => p.head(),
        Seg::Arg(i) => p.arg(i as usize),
        Seg::FnBody => p.fn_body(),
        Seg::Bind(i) => p.bind(i as usize),
        Seg::LetBody => p.let_body(),
        Seg::Cond => p.cond(),
        Seg::Then => p.then_branch(),
        Seg::Else => p.else_branch(),
        Seg::Scrutinee => p.scrutinee(),
        Seg::Rhs(i) => p.arm(i as usize).rhs(),
        Seg::Expr => p.expr(),
        Seg::Quoted => p.quoted(),
        Seg::Spliced => p.spliced(),
        Seg::Handled => p.handled(),
        Seg::Clause(i) => p.clause(i as usize).clause_body(),
        Seg::Ret => p.ret().clause_body(),
    }
}

/// For each HIR clause of a `handle` of an effect with operations `ops` (operation order), the
/// index of the source clause that handles it. An operation's name is one segment relative to
/// its effect's namespace (`ctor_binder` in resolve.rs puts every operation there), so a source
/// clause, written `get`, `st.get`, `lib.st.get` or an alias's `b.get`, handles the operation
/// named by its last segment.
fn clause_order(ops: &[String], h: &Handle) -> Result<Vec<usize>, String> {
    let mut order = vec![usize::MAX; ops.len()];
    for (i, c) in h.clauses.iter().enumerate() {
        let name = last_segment(&c.op);
        match ops.iter().position(|o| o == name) {
            Some(j) if order[j] == usize::MAX => order[j] = i,
            Some(j) => {
                return Err(format!(
                    "clauses {} and {i} both handle operation `{}`",
                    order[j], ops[j]
                ));
            }
            None => {
                return Err(format!(
                    "clause {i} names `{}`, which is not an operation of its effect ({})",
                    c.op,
                    ops.join(", ")
                ));
            }
        }
    }
    match order.iter().position(|&i| i == usize::MAX) {
        Some(j) => Err(format!("no clause handles operation `{}`", ops[j])),
        None => Ok(order),
    }
}

/// The steps from the root to surface expression `s`, root first.
fn steps_to(surf: &[Surf], mut s: u32) -> Vec<Seg> {
    let mut segs = Vec::new();
    while surf[s as usize].parent != NO_PARENT {
        segs.push(surf[s as usize].seg);
        s = surf[s as usize].parent;
    }
    segs.reverse();
    segs
}

fn path_of(root: &AstPath, surf: &[Surf], s: u32) -> AstPath {
    steps_to(surf, s).into_iter().fold(root.clone(), apply)
}

impl SourceMap {
    /// Pairs `hir` (a member's body) with `root`, the surface expression it was checked from at
    /// `root_path`. An `Err` says where they disagree.
    /// `effects` names the operations of the effects its `handle`s handle.
    pub fn build(
        name: &str,
        root_path: AstPath,
        root: Expr,
        hir: &HCore,
        effects: &dyn EffectOps,
    ) -> Result<SourceMap, String> {
        let mut surf = vec![Surf {
            parent: NO_PARENT,
            seg: Seg::Expr,
        }];
        let mut nodes: Vec<NodeInfo> = Vec::new();
        let mut stack = vec![Work::new(hir, Item::Expr(&root), 0, NO_NODE)];
        while let Some(w) = stack.pop() {
            let Work {
                h,
                mut item,
                surf: mut s,
                parent,
                enters,
                fun_pos,
                stage,
            } = w;
            // Surface forms that are not HIR nodes of their own, and those that become chains.
            if let Item::Expr(mut e) = item {
                loop {
                    match e {
                        Expr::The(_, inner) => {
                            s = sub(&mut surf, s, Seg::Expr);
                            e = inner;
                        }
                        Expr::Let(bs, body) if bs.is_empty() => {
                            s = sub(&mut surf, s, Seg::LetBody);
                            e = body;
                        }
                        _ => break,
                    }
                }
                item = match e {
                    Expr::App(f, args) => Item::Spine {
                        f,
                        args,
                        k: args.len().max(1),
                    },
                    Expr::Fn(ps, body) => Item::Lams { ps, body, i: 0 },
                    Expr::Let(bs, body) => Item::Lets { bs, body, i: 0 },
                    e => Item::Expr(e),
                };
            }
            let id = nodes.len() as NodeId;
            let mut kids: Vec<Work> = Vec::new();
            let mut stop = false;
            let ok = match (&item, h) {
                (Item::Expr(Expr::Lit(_)), HCore::Lit(_)) => true,
                (Item::Unit, HCore::Lit(Lit::Unit)) => true,
                (
                    Item::Expr(Expr::Var(_)),
                    HCore::Var { .. }
                    | HCore::Ref { .. }
                    | HCore::Builtin { .. }
                    | HCore::Op { .. },
                ) => true,
                (Item::Expr(Expr::Ctor(_, args)), HCore::Ctor { args: hargs, .. })
                    if args.len() == hargs.len() =>
                {
                    for (i, (a, ha)) in args.iter().zip(hargs).enumerate() {
                        let c = sub(&mut surf, s, Seg::Arg(i as u32));
                        kids.push(Work::new(ha, Item::Expr(a), c, id));
                    }
                    true
                }
                (Item::Spine { f, args, k }, HCore::App(hf, ha)) => {
                    stop = !fun_pos;
                    let mut fun = if *k > 1 {
                        Work::new(hf, Item::Spine { f, args, k: k - 1 }, s, id)
                    } else {
                        let c = sub(&mut surf, s, Seg::Head);
                        Work::new(hf, Item::Expr(f), c, id)
                    };
                    fun.fun_pos = true;
                    kids.push(fun);
                    if args.is_empty() {
                        kids.push(Work::new(ha, Item::Unit, s, id));
                    } else {
                        let c = sub(&mut surf, s, Seg::Arg(*k as u32 - 1));
                        kids.push(Work::new(ha, Item::Expr(&args[k - 1]), c, id));
                    }
                    true
                }
                (
                    Item::Clause {
                        names,
                        body,
                        seg,
                        i,
                    },
                    HCore::Lam { body: hb, .. },
                ) => {
                    let name = names[*i];
                    let mut kid = if i + 1 < names.len() {
                        let item = Item::Clause {
                            names: names.clone(),
                            body,
                            seg: *seg,
                            i: i + 1,
                        };
                        Work::new(hb, item, s, id)
                    } else {
                        let c = sub(&mut surf, s, *seg);
                        Work::new(hb, Item::Expr(body), c, id)
                    };
                    kid.enters = vec![(binder(id), name.to_string())];
                    kids.push(kid);
                    true
                }
                (
                    Item::Expr(Expr::Handle(sh)),
                    HCore::Handle {
                        effect,
                        body: hb,
                        clauses,
                        ret,
                        ..
                    },
                ) => {
                    let at = path_of(&root_path, &surf, s);
                    if sh.clauses.len() != clauses.len() {
                        return Err(format!(
                            "at {at}: the source's handle has {} operation clauses but the code's has {}",
                            sh.clauses.len(),
                            clauses.len()
                        ));
                    }
                    if sh.ret.is_some() != ret.is_some() {
                        let (src, code) = if sh.ret.is_some() {
                            ("has", "has none")
                        } else {
                            ("has none", "has one")
                        };
                        return Err(format!(
                            "at {at}: the source's handle {src} return clause but the code's {code}"
                        ));
                    }
                    stop = true;
                    let order = if clauses.len() == 1 {
                        vec![0]
                    } else {
                        let ops = effects.op_names(effect).map_err(|d| {
                            format!(
                                "at {at}: the handled effect #{} can't be read: {}",
                                effect.short(),
                                d.message
                            )
                        })?;
                        if ops.len() != clauses.len() {
                            return Err(format!(
                                "at {at}: the code has {} clauses but its effect has {} operations",
                                clauses.len(),
                                ops.len()
                            ));
                        }
                        clause_order(&ops, sh).map_err(|why| format!("at {at}: {why}"))?
                    };
                    let c = sub(&mut surf, s, Seg::Handled);
                    kids.push(Work::new(hb, Item::Expr(&sh.body), c, id));
                    for (hc, &i) in clauses.iter().zip(&order) {
                        let cl = &sh.clauses[i];
                        let names = cl.params.iter().chain([&cl.resume]).map(String::as_str);
                        let item = Item::Clause {
                            names: names.collect(),
                            body: &cl.body,
                            seg: Seg::Clause(i as u32),
                            i: 0,
                        };
                        kids.push(Work::new(hc, item, s, id));
                    }
                    if let (Some(rc), Some(hr)) = (&sh.ret, ret) {
                        let item = Item::Clause {
                            names: vec![rc.param.as_str()],
                            body: &rc.body,
                            seg: Seg::Ret,
                            i: 0,
                        };
                        kids.push(Work::new(hr, item, s, id));
                    }
                    true
                }
                (Item::Lams { ps, body, i }, HCore::Lam { body: hb, .. }) => {
                    let n = ps.len().max(1);
                    let name = ps.get(*i).map_or("_", String::as_str);
                    let mut kid = if i + 1 < n {
                        Work::new(hb, Item::Lams { ps, body, i: i + 1 }, s, id)
                    } else {
                        let c = sub(&mut surf, s, Seg::FnBody);
                        Work::new(hb, Item::Expr(body), c, id)
                    };
                    kid.enters = vec![(binder(id), name.to_string())];
                    kids.push(kid);
                    true
                }
                (
                    Item::Lets { bs, body, i },
                    HCore::Let {
                        value, body: hb, ..
                    },
                ) => {
                    stop = *i == 0;
                    let c = sub(&mut surf, s, Seg::Bind(*i as u32));
                    kids.push(Work::new(value, Item::Expr(&bs[*i].1), c, id));
                    let mut kid = if i + 1 < bs.len() {
                        Work::new(hb, Item::Lets { bs, body, i: i + 1 }, s, id)
                    } else {
                        let c = sub(&mut surf, s, Seg::LetBody);
                        Work::new(hb, Item::Expr(body), c, id)
                    };
                    kid.enters = vec![(binder(id), bs[*i].0.clone())];
                    kids.push(kid);
                    true
                }
                (Item::Expr(Expr::LetRec(lr)), HCore::LetRec { binds, body: hb }) => {
                    if lr.binds.len() != binds.len() {
                        let at = path_of(&root_path, &surf, s);
                        return Err(format!(
                            "at {at}: the source's letrec has {} members but the code's has {}",
                            lr.binds.len(),
                            binds.len()
                        ));
                    }
                    stop = true;
                    // Every member is in scope in every value and in the body.
                    let enters: Vec<(Binder, String)> = lr
                        .binds
                        .iter()
                        .enumerate()
                        .map(|(j, b)| {
                            let at = Binder {
                                node: id,
                                arm: 0,
                                index: j as u32,
                            };
                            (at, b.name.clone())
                        })
                        .collect();
                    for (i, (b, hbind)) in lr.binds.iter().zip(binds).enumerate() {
                        let c = sub(&mut surf, s, Seg::Bind(i as u32));
                        let mut kid = Work::new(&hbind.value, Item::Expr(&b.value), c, id);
                        kid.enters = enters.clone();
                        kids.push(kid);
                    }
                    let c = sub(&mut surf, s, Seg::LetBody);
                    let mut kid = Work::new(hb, Item::Expr(&lr.body), c, id);
                    kid.enters = enters;
                    kids.push(kid);
                    true
                }
                (Item::Expr(Expr::If(c, t, e)), HCore::If(hc, ht, he)) => {
                    stop = true;
                    for (x, hx, seg) in [(c, hc, Seg::Cond), (t, ht, Seg::Then), (e, he, Seg::Else)]
                    {
                        let cs = sub(&mut surf, s, seg);
                        kids.push(Work::new(hx, Item::Expr(x), cs, id));
                    }
                    true
                }
                (
                    Item::Expr(Expr::Match(scrut, arms)),
                    HCore::Match {
                        scrut: hs,
                        arms: harms,
                        ..
                    },
                ) if arms.len() == harms.len() => {
                    stop = true;
                    let c = sub(&mut surf, s, Seg::Scrutinee);
                    kids.push(Work::new(hs, Item::Expr(scrut), c, id));
                    for (i, (arm, (hp, hb))) in arms.iter().zip(harms).enumerate() {
                        let vars = pattern_vars(&arm.pat);
                        if vars.len() != pattern_binders(hp) as usize {
                            let at = path_of(&root_path, &surf, s).arm(i).pat();
                            return Err(format!(
                                "at {at}: the pattern binds {} variables but the code binds {}",
                                vars.len(),
                                pattern_binders(hp)
                            ));
                        }
                        let c = sub(&mut surf, s, Seg::Rhs(i as u32));
                        let mut kid = Work::new(hb, Item::Expr(&arm.rhs), c, id);
                        kid.enters = vars
                            .into_iter()
                            .enumerate()
                            .map(|(j, v)| {
                                (
                                    Binder {
                                        node: id,
                                        arm: i as u32,
                                        index: j as u32,
                                    },
                                    v.to_string(),
                                )
                            })
                            .collect();
                        kids.push(kid);
                    }
                    true
                }
                (Item::Expr(Expr::Quote(e)), HCore::Quote(hb)) => {
                    let c = sub(&mut surf, s, Seg::Quoted);
                    let mut kid = Work::new(hb, Item::Expr(e), c, id);
                    kid.stage = 1;
                    kids.push(kid);
                    true
                }
                (Item::Expr(Expr::Splice(e)), HCore::Splice(hb)) => {
                    let c = sub(&mut surf, s, Seg::Spliced);
                    let mut kid = Work::new(hb, Item::Expr(e), c, id);
                    kid.stage = -1;
                    kids.push(kid);
                    true
                }
                _ => false,
            };
            if !ok {
                return Err(format!(
                    "at {}: the source has {} but the code has {}",
                    path_of(&root_path, &surf, s),
                    surface_kind(&item),
                    hir_kind(h)
                ));
            }
            nodes.push(NodeInfo {
                surf: s,
                parent,
                enters,
                stop: stop && stage <= 0,
                runs: stage == 0 || (stage == 1 && matches!(h, HCore::Splice(_))),
            });
            for k in &mut kids {
                k.stage += stage;
            }
            stack.extend(kids.into_iter().rev());
        }
        // In preorder, each leading lambda's only child is the next node.
        let mut body: NodeId = 0;
        let mut b = hir;
        while let HCore::Lam { body: inner, .. } = b {
            body += 1;
            b = inner;
        }
        Ok(SourceMap {
            name: name.to_string(),
            root_path,
            wrapped: None,
            guard: None,
            root,
            surf,
            nodes,
            body,
            spliced: matches!(hir, HCore::Splice(_)),
        })
    }

    /// `build` for a spec property: `root` is `with_self`'s `(fn (T) (let ((T (the Ty T))) BODY))`.
    /// BODY's nodes get BODY's own paths under `root_path` (as `prepare_spec_prop` reroots
    /// diagnostics); the wrapper's nodes are at `root_path` and are not stops. Navigation
    /// (`expr`, `scope`) stays on the wrapped expression.
    pub fn build_property(
        name: &str,
        root_path: AstPath,
        root: Expr,
        hir: &HCore,
        effects: &dyn EffectOps,
    ) -> Result<SourceMap, String> {
        let m = SourceMap::build(name, root_path, root, hir, effects)?;
        // The wrapper's nodes come first in preorder (the let's value precedes its body).
        Ok(m.wrapping(&WRAPPED_BODY))
    }

    /// `self`, whose root wraps the user's expression at `body`: the wrapper's nodes, which
    /// come first in preorder, are at the root path and are not stops.
    fn wrapping(mut self, body: &'static [Seg]) -> SourceMap {
        self.wrapped = Some(body);
        for n in 0..self.nodes.len() {
            if steps_to(&self.surf, self.nodes[n].surf).starts_with(body) {
                break;
            }
            self.nodes[n].stop = false;
        }
        self
    }

    /// `self` (the map of a guarded property's unguarded HIR, `build_property`) with the guard
    /// (V6 A3) put back: the property's BODY root is node `at`; the guard is `(if cond BODY
    /// true)`. The guard's nodes (the `if`, `cond`'s, the `true`) are at the property's root
    /// path and are not stops; BODY's nodes keep their paths and scopes, renumbered.
    fn guarded(mut self, at: usize, cond: &HCore) -> SourceMap {
        let shift = 1 + cond.preorder().len() as NodeId;
        let at_id = at as NodeId;
        let renumber = |n: NodeId| {
            if n != NO_NODE && n >= at_id {
                n + shift
            } else {
                n
            }
        };
        let body_surf = self.nodes[at].surf;
        let twin = self.surf.len() as u32;
        self.surf.push(self.surf[body_surf as usize]);
        self.guard = Some(twin);
        let node = |parent: NodeId, enters: Vec<(Binder, String)>| NodeInfo {
            surf: twin,
            parent,
            enters,
            stop: false,
            runs: true,
        };
        let mut body: Vec<NodeInfo> = self.nodes.split_off(at);
        let parent = body[0].parent;
        for (i, n) in body.iter_mut().enumerate() {
            n.parent = if i == 0 { at_id } else { renumber(n.parent) };
            for (b, _) in &mut n.enters {
                b.node = renumber(b.node);
            }
        }
        // The `if` takes BODY's place under the last input lambda, and its binder.
        let enters = std::mem::take(&mut body[0].enters);
        self.nodes.push(node(parent, enters));
        // `cond`'s nodes, in preorder, with their parents.
        let mut stack = vec![(cond, at_id)];
        while let Some((h, parent)) = stack.pop() {
            let id = self.nodes.len() as NodeId;
            self.nodes.push(node(parent, Vec::new()));
            let kids: Vec<&HCore> = match h {
                HCore::App(f, a) => vec![f, a],
                HCore::If(a, b, c) => vec![a, b, c],
                _ => Vec::new(),
            };
            stack.extend(kids.into_iter().rev().map(|k| (k, id)));
        }
        self.nodes.extend(body);
        self.nodes.push(node(at_id, Vec::new()));
        self
    }

    /// The map of an evaluated expression `src` (an `eval` source) checked to `def`. When `def`
    /// is `src` run inside std's edge handler (`EvalContext::check_edge_expr`), the handler's
    /// nodes are at `expr` and the rest at `src`'s own paths.
    pub fn for_expr(
        src: &str,
        def: &HDef,
        effects: &dyn EffectOps,
    ) -> Result<SourceMap, Diagnostic> {
        let (_, e) = parse_eval(src)?;
        let wrapped = crate::context::edge_wrap(crate::view::EDGE_HANDLER, &e);
        match SourceMap::build("expr", AstPath::root("expr"), e, &def.body, effects) {
            Ok(m) => Ok(m),
            Err(why) => {
                SourceMap::build("expr", AstPath::root("expr"), wrapped, &def.body, effects)
                    .map(|m| m.wrapping(&EDGE_BODY))
                    .map_err(|_| no_map("expr", why))
            }
        }
    }

    /// The number of nodes (the body's `preorder().len()`).
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Node `n`'s path.
    pub fn path(&self, n: NodeId) -> AstPath {
        if self.guard == Some(self.nodes[n as usize].surf) {
            return self.root_path.clone();
        }
        let Some(body) = self.wrapped else {
            return path_of(&self.root_path, &self.surf, self.nodes[n as usize].surf);
        };
        let steps = steps_to(&self.surf, self.nodes[n as usize].surf);
        match steps.strip_prefix(body) {
            Some(rest) => rest
                .iter()
                .fold(self.root_path.clone(), |p, s| apply(p, *s)),
            None => self.root_path.clone(),
        }
    }

    /// The steps from the walked root expression to node `n`'s surface expression (through a
    /// spec property's wrapper, unlike `path`).
    pub(crate) fn steps(&self, n: NodeId) -> Vec<Seg> {
        steps_to(&self.surf, self.nodes[n as usize].surf)
    }

    /// The surface expression node `n` came from.
    pub fn expr(&self, n: NodeId) -> &Expr {
        let mut e = &self.root;
        for seg in steps_to(&self.surf, self.nodes[n as usize].surf) {
            e = step(e, seg).expect("the walk recorded only steps that exist");
        }
        e
    }

    /// Node `n`'s source, abbreviated.
    pub fn text(&self, n: NodeId) -> String {
        abbreviate(&self.expr(n).to_sexpr(), TEXT_WIDTH)
    }

    /// `in NAME: TEXT`.
    pub fn location(&self, n: NodeId) -> String {
        format!("in {}: {}", self.name, self.text(n))
    }

    /// Whether node `n` is a stop: an application spine head, an `if`, a `match`, a `letrec`,
    /// a `handle`, or the first `let` of a surface `let`.
    pub fn is_stop(&self, n: NodeId) -> bool {
        self.nodes[n as usize].stop
    }

    /// The binders in scope at `n`, outermost first, with their source names.
    pub fn scope(&self, n: NodeId) -> Vec<(Binder, String)> {
        let mut chain = Vec::new();
        let mut cur = n;
        while cur != NO_NODE {
            let info = &self.nodes[cur as usize];
            chain.push(&info.enters);
            cur = info.parent;
        }
        chain.into_iter().rev().flatten().cloned().collect()
    }

    /// The outermost node sharing `n`'s path (e.g. the first `Lam` of a `fn`).
    pub fn outermost(&self, n: NodeId) -> NodeId {
        let mut cur = n;
        loop {
            let info = &self.nodes[cur as usize];
            if info.parent == NO_NODE || self.nodes[info.parent as usize].surf != info.surf {
                return cur;
            }
            cur = info.parent;
        }
    }

    /// Every node whose path is `path`, in preorder (a call spine's applications share one
    /// path, as do a `fn`'s lambdas and a multi-binding `let`'s lets).
    pub fn nodes_at(&self, path: &str) -> Vec<NodeId> {
        (0..self.nodes.len() as NodeId)
            .filter(|n| self.path(*n).to_string() == path)
            .collect()
    }

    /// The paths of evaluated nodes nearest below `prefix` (each has no other such path between
    /// it and `prefix`), in preorder, at most `max`; if there are none, `prefix` itself when it
    /// is such a path. What a `debug.no_path` hint offers.
    pub fn paths_under(&self, prefix: &str, max: usize) -> Vec<String> {
        let mut below: Vec<String> = Vec::new();
        let mut at = false;
        for n in 0..self.nodes.len() as NodeId {
            if !self.runs(n) {
                continue;
            }
            let p = self.path(n).to_string();
            at |= p == prefix;
            let under = p
                .strip_prefix(prefix)
                .is_some_and(|rest| rest.starts_with('/'));
            if under && !below.contains(&p) {
                below.push(p);
            }
        }
        let nearest: Vec<String> = below
            .iter()
            .filter(|p| {
                !below.iter().any(|q| {
                    p.strip_prefix(q.as_str())
                        .is_some_and(|r| r.starts_with('/'))
                })
            })
            .take(max)
            .cloned()
            .collect();
        if nearest.is_empty() && at {
            return vec![prefix.to_string()];
        }
        nearest
    }

    /// Whether node `n` is evaluated when its code runs (quoted code is data, except the
    /// splices in it).
    pub fn runs(&self, n: NodeId) -> bool {
        self.nodes[n as usize].runs
    }

    /// The first node under the root's leading lambdas (node 0 if the root is no lambda): the
    /// body of the function a definition lowers to, or a constant's initializer.
    pub fn body(&self) -> NodeId {
        self.body
    }

    /// Whether the root is a stage-0 `splice` (a definition generated by its expansion, whose
    /// nodes below the root have no marks).
    pub fn is_spliced(&self) -> bool {
        self.spliced
    }

    /// Test support: whether surface `expr(n)`'s form fits HIR node `h`.
    pub fn kind_agrees(&self, n: NodeId, h: &HCore) -> bool {
        matches!(
            (self.expr(n), h),
            (Expr::Lit(_), HCore::Lit(_))
                | (
                    Expr::Var(_),
                    HCore::Var { .. }
                        | HCore::Ref { .. }
                        | HCore::Builtin { .. }
                        | HCore::Op { .. }
                )
                | (Expr::Ctor(..), HCore::Ctor { .. })
                | (Expr::App(..), HCore::App(..))
                | (Expr::Fn(..), HCore::Lam { .. })
                | (Expr::Let(..), HCore::Let { .. })
                | (Expr::LetRec(_), HCore::LetRec { .. })
                | (Expr::If(..), HCore::If(..))
                | (Expr::Match(..), HCore::Match { .. })
                | (Expr::Quote(_), HCore::Quote(_))
                | (Expr::Splice(_), HCore::Splice(_))
                | (Expr::Handle(_), HCore::Handle { .. } | HCore::Lam { .. })
        ) || matches!((self.expr(n), h), (Expr::App(_, args), HCore::Lit(Lit::Unit)) if args.is_empty())
    }
}

/// Records surface expression `seg` steps to from `parent`.
fn sub(surf: &mut Vec<Surf>, parent: u32, seg: Seg) -> u32 {
    surf.push(Surf { parent, seg });
    (surf.len() - 1) as u32
}

fn binder(node: NodeId) -> Binder {
    Binder {
        node,
        arm: 0,
        index: 0,
    }
}

fn no_map(name: &str, why: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::new("internal", format!("no source map for `{name}`: {why}"))
}

/// `s` printed canonically, cut to at most `width` columns: lists keep their head (itself
/// abbreviated if need be) and whole children while they fit, then ` …)`.
pub fn abbreviate(s: &Sexpr, width: usize) -> String {
    let full = s.to_string();
    if full.chars().count() <= width {
        return full;
    }
    let out = match s {
        Sexpr::List(items) if !items.is_empty() => {
            // Room for `(`, `)` and, when children follow, ` …`.
            let room = if items.len() > 1 { 4 } else { 2 };
            let mut out = format!("({}", abbreviate(&items[0], width.saturating_sub(room)));
            let mut len = out.chars().count();
            for it in &items[1..] {
                let t = it.to_string();
                let tl = t.chars().count();
                // The child and its space, then ` …)` unless it is the last child.
                let tail = if std::ptr::eq(it, items.last().unwrap()) {
                    1
                } else {
                    3
                };
                if len + 1 + tl + tail > width {
                    out.push_str(" …");
                    break;
                }
                out.push(' ');
                out.push_str(&t);
                len += 1 + tl;
            }
            out.push(')');
            out
        }
        _ => full,
    };
    if out.chars().count() <= width {
        return out;
    }
    out.chars()
        .take(width.saturating_sub(1))
        .chain(['…'])
        .collect()
}

impl Codebase {
    /// The source map of stored member `idx` of group `hash`: a definition's body, a law's body
    /// (a `refines` law's elaboration) or a spec property's wrapped body, each at the path the
    /// checker gave it.
    pub fn source_map(&self, hash: &Hash, idx: u32) -> Result<SourceMap, Diagnostic> {
        let m = MemberRef { hash: *hash, idx };
        let row =
            member(&self.conn, m)?.ok_or_else(|| internal(format!("no member {hash}:{idx}")))?;
        let name = match row.kind {
            Kind::Data => return Err(no_map(&row.display_name, "it is a data type")),
            Kind::Effect => return Err(no_map(&row.display_name, "it is an effect")),
            k => member_name(&self.conn, k, m)?,
        };
        let defs = self.term_group(hash)?;
        let def = defs
            .get(idx as usize)
            .ok_or_else(|| no_map(&name, "its group has no such member"))?;
        let forms = parse_forms(&row.source).map_err(|ds| {
            no_map(
                &name,
                format!(
                    "its source does not parse: {}",
                    ds.first().map_or("", |d| d.message.as_str())
                ),
            )
        })?;
        let (root_path, expr, wrapped) = match (row.kind, forms.into_iter().next()) {
            (Kind::Term, Some(Form::Top(TopLevel::Def(d)))) => {
                (AstPath::root(d.name).body(), d.body, false)
            }
            (Kind::Law, Some(Form::Law(l))) => (AstPath::root(l.name).body(), l.body, false),
            (Kind::Law, Some(Form::Refines(r))) => {
                let env = self.env()?;
                let refined = elaborate_refines(&env, &r).map_err(|ds| {
                    no_map(
                        &name,
                        format!(
                            "it no longer elaborates: {}",
                            ds.first().map_or("", |d| d.message.as_str())
                        ),
                    )
                })?;
                (AstPath::root(r.name).body(), refined.expr, false)
            }
            (Kind::Law, Some(Form::EffectLaw(l))) => (
                alang_types::law_root(&l.effect, &l.law.name),
                l.law.body,
                false,
            ),
            // Re-elaborated from its effect's stored law, as it was prepared.
            (Kind::Law, Some(form @ Form::Conforms(_))) => {
                let env = self.env()?;
                let (expr, _) =
                    crate::props::property_expr(&self.conn, &env, &form).map_err(|ds| {
                        no_map(
                            &name,
                            format!(
                                "it no longer elaborates: {}",
                                ds.first().map_or("", |d| d.message.as_str())
                            ),
                        )
                    })?;
                (AstPath::root(name.clone()).body(), expr, false)
            }
            (Kind::Spec, Some(Form::Spec(s))) if s.props.len() == 1 => {
                let p = &s.props[0];
                (
                    AstPath::root(prop_name(&s.name, &p.name)).body(),
                    with_self(&self.env()?, &s.name, &s.ty, &p.body),
                    true,
                )
            }
            // A requires row is checked as a definition of its body (`requires_def`).
            (Kind::Spec, Some(Form::Spec(s))) if s.props.is_empty() && s.requires.len() == 1 => {
                let r = &s.requires[0];
                (
                    AstPath::root(prop_name(&s.name, &r.name)).body(),
                    r.body.clone(),
                    false,
                )
            }
            _ => {
                return Err(no_map(
                    &name,
                    "its stored source is not the form it was stored from",
                ));
            }
        };
        let is_requires = |h: &Hash| crate::requires::is_requires_group(&self.conn, h);
        let guard = if wrapped {
            crate::requires::guard_of(def, &is_requires)?
        } else {
            None
        };
        let built = if let Some(g) = guard {
            // The source is the user's: map the property without its guard, then add it.
            let plain = g.unguarded(def);
            SourceMap::build_property(&name, root_path, expr, &plain.body, self)
                .map(|m| m.guarded(g.body_index(), g.cond))
        } else if wrapped {
            SourceMap::build_property(&name, root_path, expr, &def.body, self)
        } else {
            SourceMap::build(&name, root_path, expr, &def.body, self)
        };
        built.map_err(|why| no_map(&name, why))
    }
}

#[cfg(test)]
mod tests {
    use crate::Codebase;

    fn map_of(src: &str, name: &str) -> (Codebase, super::SourceMap) {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(src).unwrap_or_else(|d| panic!("{d:#?}"));
        let (h, i) = cb.eval_context().unwrap().resolver().term(name).unwrap();
        let m = cb.source_map(&h, i).unwrap_or_else(|d| panic!("{d:#?}"));
        (cb, m)
    }

    #[test]
    fn every_node_of_a_definition_gets_its_path() {
        let (_, m) = map_of("(def f (fn (x y) (if (< x y) (f y x) x)))", "f");
        let paths: Vec<String> = (0..m.len() as u32).map(|n| m.path(n).to_string()).collect();
        assert_eq!(
            paths,
            [
                "f/body",
                "f/body",         // Lam x, Lam y
                "f/body/fn-body", // if
                "f/body/fn-body/cond",
                "f/body/fn-body/cond",      // App App
                "f/body/fn-body/cond/head", // <
                "f/body/fn-body/cond/arg[0]",
                "f/body/fn-body/cond/arg[1]",
                "f/body/fn-body/then",
                "f/body/fn-body/then",
                "f/body/fn-body/then/head",
                "f/body/fn-body/then/arg[0]",
                "f/body/fn-body/then/arg[1]",
                "f/body/fn-body/else",
            ]
        );
        assert_eq!(m.outermost(1), 0);
        assert_eq!(m.outermost(4), 3);
        assert_eq!(m.outermost(2), 2);
    }

    #[test]
    fn text_is_abbreviated_source() {
        let (_, m) = map_of(
            "(def insert (fn (x t) (if (< x t) (insert (+ x 1000000) (+ t 1000000)) (+ x t))))",
            "insert",
        );
        assert_eq!(m.text(2), "(if (< x t) …)");
        assert_eq!(m.text(3), "(< x t)");
        assert_eq!(m.location(2), "in insert: (if (< x t) …)");
    }

    #[test]
    fn stops_are_applications_ifs_matches_and_first_lets() {
        let (_, m) = map_of(
            "(def f (fn (x) (let ((a (+ x 1)) (b 2)) (match a (0 b) (_ (f b))))))",
            "f",
        );
        let stops: Vec<u32> = (0..m.len() as u32).filter(|n| m.is_stop(*n)).collect();
        // 0 Lam, 1 Let₀, 2–6 (+ x 1) (2 is its outer App), 7 Let₁, 8 the literal 2, 9 match,
        // 10 a, 11 b, 12–14 (f b). Let₁ shares Let₀'s path and is not a stop.
        assert_eq!(stops, [1, 2, 9, 12]);
    }

    #[test]
    fn a_zero_argument_call_applies_unit_at_its_own_path() {
        let (_, m) = map_of("(def g (fn () 1))\n(def f (fn (x) (g)))", "f");
        let paths: Vec<String> = (0..m.len() as u32).map(|n| m.path(n).to_string()).collect();
        assert_eq!(
            paths,
            [
                "f/body",
                "f/body/fn-body",
                "f/body/fn-body/head",
                "f/body/fn-body"
            ]
        );
        assert!(m.is_stop(1));
        assert_eq!(m.outermost(3), 1);
        let (_, g) = map_of("(def g (fn () 1))", "g");
        let names: Vec<String> = g.scope(1).into_iter().map(|(_, n)| n).collect();
        assert_eq!(names, ["_"]);
    }

    #[test]
    fn scope_names_binders_in_hir_order() {
        let (_, m) = map_of(
            "(data P (P Int Int))\n(def f (fn (x) (let ((y x)) (match (P x y) ((P a _) a)))))",
            "f",
        );
        let last = m.len() as u32 - 1; // the arm body `a`
        let scope = m.scope(last);
        let names: Vec<&str> = scope.iter().map(|(_, n)| n.as_str()).collect();
        assert_eq!(names, ["x", "y", "a"]);
        let binders: Vec<super::Binder> = scope.iter().map(|(b, _)| *b).collect();
        // Lam 0, Let 1 (value `x` is 2), match 3.
        assert_eq!(
            binders,
            [
                super::Binder {
                    node: 0,
                    arm: 0,
                    index: 0
                },
                super::Binder {
                    node: 1,
                    arm: 0,
                    index: 0
                },
                super::Binder {
                    node: 3,
                    arm: 0,
                    index: 0
                },
            ]
        );
        // A let's value does not see its own binder.
        let names: Vec<String> = m.scope(2).into_iter().map(|(_, n)| n).collect();
        assert_eq!(names, ["x"]);
    }

    #[test]
    fn the_and_nested_patterns_walk_through() {
        let (_, m) = map_of(
            "(data P (P Int Int))\n(def f (fn (p) (the Int (match p ((P a b) (+ a b))))))",
            "f",
        );
        assert_eq!(m.path(1).to_string(), "f/body/fn-body/expr");
        let last = m.len() as u32 - 1;
        assert_eq!(
            m.path(last).to_string(),
            "f/body/fn-body/expr/arm[0]/rhs/arg[1]"
        );
        let names: Vec<String> = m.scope(last).into_iter().map(|(_, n)| n).collect();
        assert_eq!(names, ["p", "a", "b"]);
    }

    #[test]
    fn laws_spec_properties_and_the_eval_expression_have_maps() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def id (fn (x) x))\n(spec id2 : (-> Int Int) (prop same (fn (n) (eq (id2 n) n))))\n\
             (def id2 (fn (x) x))\n(law l (fn (n) (eq (id n) n)))\n(refines r id2 id)",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let mut seen = Vec::new();
        for p in cb.props().unwrap() {
            let m = cb
                .source_map(&p.member.hash, p.member.idx)
                .unwrap_or_else(|d| panic!("{}: {d:#?}", p.name));
            assert!(!m.is_empty(), "{}", p.name);
            assert_eq!(m.name(), p.name);
            seen.push((p.name.clone(), m.path(0).to_string()));
        }
        seen.sort();
        assert_eq!(
            seen,
            [
                ("id2/same".to_string(), "id2/same/body".to_string()),
                ("l".to_string(), "l/body".to_string()),
                ("r".to_string(), "r/body".to_string()),
            ]
        );
        let cx = cb.eval_context().unwrap();
        let (_, e) = alang_syntax::parse_eval("(id 3)").unwrap();
        let checked =
            alang_types::check_expr(cx.env(), &cx.resolve_expr(&Default::default(), &e).unwrap())
                .unwrap();
        let def = cx.convert(&checked).unwrap();
        let m = super::SourceMap::for_expr("(id 3)", &def, &cb).unwrap();
        assert_eq!(m.location(0), "in expr: (id 3)");
    }

    #[test]
    fn a_spec_property_reports_its_own_paths_and_its_wrapper_does_not_stop() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(spec inc : (-> Int Int) (prop up (fn (n) (< n (inc n)))))\n(def inc (fn (x) (+ x 1)))",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let p = cb.props().unwrap().into_iter().next().unwrap();
        let m = cb.source_map(&p.member.hash, p.member.idx).unwrap();
        let paths: Vec<String> = (0..m.len() as u32).map(|n| m.path(n).to_string()).collect();
        assert_eq!(
            paths,
            [
                "inc/up/body", // the wrapper's Lam (inc)
                "inc/up/body", // its Let (inc)
                "inc/up/body", // (the Ty inc)
                "inc/up/body", // Lam n
                "inc/up/body/fn-body",
                "inc/up/body/fn-body",
                "inc/up/body/fn-body/head",
                "inc/up/body/fn-body/arg[0]",
                "inc/up/body/fn-body/arg[1]",
                "inc/up/body/fn-body/arg[1]/head",
                "inc/up/body/fn-body/arg[1]/arg[0]",
            ]
        );
        let stops: Vec<u32> = (0..m.len() as u32).filter(|n| m.is_stop(*n)).collect();
        assert_eq!(stops, [4, 8]);
        // Navigation stays on the wrapped expression.
        assert!(matches!(m.expr(1), alang_syntax::Expr::Let(..)));
        let names: Vec<String> = m.scope(4).into_iter().map(|(_, n)| n).collect();
        assert_eq!(names, ["inc", "inc", "n"]);
    }

    #[test]
    fn quoted_code_has_no_stops_but_splices_in_it_do() {
        let (_, m) = map_of(
            "(def two (quote 2))\n(def f (fn (x) (quote (+ (splice (if x two two)) 1))))",
            "f",
        );
        let stops: Vec<String> = (0..m.len() as u32)
            .filter(|n| m.is_stop(*n))
            .map(|n| m.path(n).to_string())
            .collect();
        assert_eq!(
            stops,
            ["f/body/fn-body/quoted/arg[0]/spliced"],
            "only the splice's if runs"
        );
    }

    #[test]
    fn abbreviate_never_exceeds_its_width() {
        let long = "a".repeat(60);
        for src in [
            format!("({long} 1 2)"),
            format!("(({long} 1) 2 3)"),
            format!("(f (g {long}) 1)"),
            format!("(if (< x t) (h {long}) 1)"),
            "(a b c d e f g h i j k l m n o p q r s t u v w x y z)".to_string(),
            format!("\"{long}\""),
        ] {
            let s = alang_syntax::read_all(&src).unwrap().remove(0);
            for w in 1..=50 {
                let t = super::abbreviate(&s, w);
                assert!(t.chars().count() <= w, "{w}: {t}");
            }
            assert_eq!(super::abbreviate(&s, 1000), s.to_string());
        }
        let s = alang_syntax::read_all(&format!("({long} 1 2)"))
            .unwrap()
            .remove(0);
        assert_eq!(
            super::abbreviate(&s, 10),
            format!("({} …)", "a".repeat(5) + "…")
        );
    }

    #[test]
    fn a_mismatch_is_an_error() {
        let (cb, _) = map_of("(def f (fn (x) x))", "f");
        let (h, i) = cb.eval_context().unwrap().resolver().term("f").unwrap();
        let body = &cb.term_group(&h).unwrap()[i as usize].body;
        let e = alang_syntax::parse_expr("(fn (x) (x 1))").unwrap();
        let err = super::SourceMap::build("f", alang_syntax::AstPath::root("f"), e, body, &cb)
            .unwrap_err();
        assert!(err.contains("f/fn-body"), "{err}");
    }

    #[test]
    fn a_letrec_member_count_mismatch_is_named() {
        let (cb, _) = map_of("(def f (fn (x) (letrec ((g (fn (k) k))) (g x))))", "f");
        let (h, i) = cb.eval_context().unwrap().resolver().term("f").unwrap();
        let body = &cb.term_group(&h).unwrap()[i as usize].body;
        let e = alang_syntax::parse_expr("(fn (x) (letrec ((g (fn (k) k)) (u (fn (k) k))) (g x)))")
            .unwrap();
        let err = super::SourceMap::build("f", alang_syntax::AstPath::root("f"), e, body, &cb)
            .unwrap_err();
        assert!(
            err.contains("at f/fn-body: the source's letrec has 2 members but the code's has 1"),
            "{err}"
        );
    }

    const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n";

    fn paths(m: &super::SourceMap) -> Vec<String> {
        (0..m.len() as u32).map(|n| m.path(n).to_string()).collect()
    }

    fn scope_names(m: &super::SourceMap, n: u32) -> Vec<String> {
        m.scope(n).into_iter().map(|(_, n)| n).collect()
    }

    #[test]
    fn a_handle_maps_its_body_clauses_in_operation_order_and_its_return_clause() {
        // The clauses are written put first; the HIR has them in operation order (get, put).
        let (_, m) = map_of(
            &format!(
                "{STATE}(def run (fn (s) (handle (put (+ (get) 1)) (put (v k) (k unit)) \
                 (get (k) (k s)) (return (x) s))))"
            ),
            "run",
        );
        let h = "run/body/fn-body";
        let want: Vec<String> = [
            "run/body",                    // 0 Lam s
            h,                             // 1 Handle
            "/handled",                    // 2 (put …)
            "/handled/head",               // 3 put
            "/handled/arg[0]",             // 4 (+ (get) 1)
            "/handled/arg[0]",             // 5 its inner App
            "/handled/arg[0]/head",        // 6 +
            "/handled/arg[0]/arg[0]",      // 7 (get)
            "/handled/arg[0]/arg[0]/head", // 8 get
            "/handled/arg[0]/arg[0]",      // 9 its unit
            "/handled/arg[0]/arg[1]",      // 10 1
            h,                             // 11 get's Lam k
            "/clause[1]/clause-body",      // 12 (k s)
            "/clause[1]/clause-body/head",
            "/clause[1]/clause-body/arg[0]",
            h,                        // 15 put's Lam v
            h,                        // 16 put's Lam k
            "/clause[0]/clause-body", // 17 (k unit)
            "/clause[0]/clause-body/head",
            "/clause[0]/clause-body/arg[0]",
            h,                     // 20 return's Lam x
            "/return/clause-body", // 21 s
        ]
        .iter()
        .map(|p| {
            if p.starts_with('/') {
                format!("{h}{p}")
            } else {
                p.to_string()
            }
        })
        .collect();
        assert_eq!(paths(&m), want);
        assert_eq!(scope_names(&m, 12), ["s", "k"]);
        assert_eq!(scope_names(&m, 17), ["s", "v", "k"]);
        assert_eq!(scope_names(&m, 21), ["s", "x"]);
        assert_eq!(scope_names(&m, 2), ["s"], "the body sees no clause binder");
        let stops: Vec<u32> = (0..m.len() as u32).filter(|n| m.is_stop(*n)).collect();
        assert_eq!(stops, [1, 2, 4, 7, 12, 17], "a handle is a stop");
        assert_eq!(m.text(12), "(k s)");
        assert!(matches!(m.expr(15), alang_syntax::Expr::Handle(_)));
        assert_eq!(m.outermost(16), 1, "clause lambdas share the handle's path");
    }

    #[test]
    fn clauses_written_with_qualified_operation_names_are_paired() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(&format!("(namespace st)\n{STATE}")).unwrap();
        cb.define(
            "(def run (fn (s) (handle (st.get) (st.put (v k) (k unit)) (st.get (k) (k s)))))",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let (h, i) = cb.eval_context().unwrap().resolver().term("run").unwrap();
        let m = cb.source_map(&h, i).unwrap_or_else(|d| panic!("{d:#?}"));
        let p = paths(&m);
        // 0 Lam, 1 Handle, 2–4 (st.get), 5 get's Lam k, 6–8 (k s), 9–10 put's Lams, 11–13.
        assert_eq!(p[6], "run/body/fn-body/clause[1]/clause-body");
        assert_eq!(p[11], "run/body/fn-body/clause[0]/clause-body");
        assert_eq!(scope_names(&m, 11), ["s", "v", "k"]);
    }

    #[test]
    fn an_evaluated_handle_has_a_map() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(STATE).unwrap();
        let src = "(handle (get) (put (v k) (k unit)) (get (k) (k 1)))";
        let cx = cb.eval_context().unwrap();
        let (_, e) = alang_syntax::parse_eval(src).unwrap();
        let checked =
            alang_types::check_expr(cx.env(), &cx.resolve_expr(&Default::default(), &e).unwrap())
                .unwrap();
        let def = cx.convert(&checked).unwrap();
        let m = super::SourceMap::for_expr(src, &def, &cb).unwrap();
        assert_eq!(m.len(), def.body.preorder().len());
        // 0 Handle, 1–3 (get), 4 get's Lam k, 5 (k 1).
        assert_eq!(m.path(5).to_string(), "expr/clause[1]/clause-body");
        // Without the effect's operations, the clauses can't be paired.
        let e = super::SourceMap::for_expr(src, &def, &super::NoEffects).unwrap_err();
        assert!(
            e.message.contains("can't be read") && e.message.contains("no effects are available"),
            "the cause survives: {}",
            e.message
        );
        // A hash that names a term, not an effect, says so.
        use super::EffectOps;
        cb.define("(def t 1)").unwrap();
        let (th, _) = cb.eval_context().unwrap().resolver().term("t").unwrap();
        let why = cb.op_names(&th).unwrap_err();
        assert!(why.message.contains("is not an effect"), "{}", why.message);
    }

    #[test]
    fn clause_order_pairs_by_last_segment() {
        let ops = ["get".to_string(), "put".to_string(), "reset".to_string()];
        let order = |src: &str| {
            let alang_syntax::Expr::Handle(h) = alang_syntax::parse_expr(src).unwrap() else {
                panic!("{src}")
            };
            super::clause_order(&ops, &h)
        };
        assert_eq!(
            order("(handle 1 (lib.st.put (v k) 1) (b.reset (k) 2) (get (k) 3))"),
            Ok(vec![2, 0, 1])
        );
        let dup = order("(handle 1 (get (k) 1) (st.get (k) 2) (put (v k) 3))").unwrap_err();
        assert!(dup.contains("both handle operation `get`"), "{dup}");
        let unknown = order("(handle 1 (get (k) 1) (sput (v k) 2) (reset (k) 3))").unwrap_err();
        assert!(unknown.contains("`sput`"), "{unknown}");
        let missing = order("(handle 1 (get (k) 1) (reset (k) 3))").unwrap_err();
        assert!(missing.contains("`put`"), "{missing}");
    }

    const RUN: &str =
        "(def run (fn (s) (handle (put (+ (get) 1)) (put (v k) (k unit)) (get (k) (k s)))))";

    fn term_map(cb: &super::Codebase, name: &str) -> super::SourceMap {
        let (h, i) = cb.eval_context().unwrap().resolver().term(name).unwrap();
        cb.source_map(&h, i).unwrap_or_else(|d| panic!("{d:#?}"))
    }

    /// The node whose path is `path`.
    fn node_at(m: &super::SourceMap, path: &str) -> u32 {
        (0..m.len() as u32)
            .find(|n| m.path(*n).to_string() == path)
            .unwrap_or_else(|| panic!("no node at {path}"))
    }

    #[test]
    fn mismatched_clause_counts_and_return_clauses_are_named() {
        let (cb, _) = map_of(&format!("{STATE}{RUN}"), "run");
        let (h, i) = cb.eval_context().unwrap().resolver().term("run").unwrap();
        let body = &cb.term_group(&h).unwrap()[i as usize].body;
        let build = |src: &str| {
            let e = alang_syntax::parse_expr(src).unwrap();
            super::SourceMap::build("run", alang_syntax::AstPath::root("run"), e, body, &cb)
                .unwrap_err()
        };
        let e = build("(fn (s) (handle (put (+ (get) 1)) (get (k) (k s))))");
        assert!(
            e.contains("has 1 operation clauses but the code's has 2"),
            "{e}"
        );
        let e = build(
            "(fn (s) (handle (put (+ (get) 1)) (put (v k) (k unit)) (get (k) (k s)) (return (x) x)))",
        );
        assert!(
            e.contains("has return clause but the code's has none"),
            "{e}"
        );
    }

    #[test]
    fn an_alias_twin_pairs_its_clauses() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(&format!("(namespace a)\n{STATE}")).unwrap();
        cb.define(&format!("(namespace b)\n{STATE}")).unwrap();
        cb.define(
            "(def run (fn (s) (handle (b.put (+ (b.get) 1)) (b.put (v k) (k unit)) (b.get (k) (k s)))))",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let m = term_map(&cb, "run");
        let n = node_at(&m, "run/body/fn-body/clause[0]/clause-body");
        assert_eq!(scope_names(&m, n), ["s", "v", "k"]);
    }

    #[test]
    fn a_renamed_or_moved_effect_keeps_the_map() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(&format!("{STATE}{RUN}")).unwrap();
        cb.rename(crate::Kind::Effect, "State", "st.Store").unwrap();
        let m = term_map(&cb, "run");
        let n = node_at(&m, "run/body/fn-body/clause[1]/clause-body");
        assert_eq!(scope_names(&m, n), ["s", "k"]);
        assert_eq!(m.text(n), "(k s)");
    }

    #[test]
    fn a_member_of_a_replaced_effect_still_maps() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(&format!("{STATE}{RUN}")).unwrap();
        let (h, i) = cb.eval_context().unwrap().resolver().term("run").unwrap();
        // run now refers to an effect hash no name has: it goes to todo, but its member stays.
        let _ = cb.update(
            "State",
            "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))",
        );
        let m = cb.source_map(&h, i).unwrap_or_else(|d| panic!("{d:#?}"));
        node_at(&m, "run/body/fn-body/clause[0]/clause-body");
    }

    #[test]
    fn laws_and_spec_properties_with_handles_map() {
        let mut cb = super::Codebase::open_in_memory().unwrap();
        cb.define(&format!(
            "{STATE}(def id (fn (x) x))\n\
             (law l (fn (n) (eq (handle (get) (put (v k) (k unit)) (get (k) (k (id n)))) n)))\n\
             (spec id2 : (-> Int Int) (prop p (fn (n) (eq (handle (id2 (get)) (put (v k) (k unit)) (get (k) (k n))) n))))\n\
             (def id2 (fn (x) x))"
        ))
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let mut seen = Vec::new();
        for p in cb.props().unwrap() {
            let m = cb
                .source_map(&p.member.hash, p.member.idx)
                .unwrap_or_else(|d| panic!("{}: {d:#?}", p.name));
            let n = node_at(
                &m,
                &format!("{}/body/fn-body/arg[0]/clause[1]/clause-body", p.name),
            );
            seen.push((p.name.clone(), scope_names(&m, n).last().cloned().unwrap()));
        }
        seen.sort();
        assert_eq!(
            seen,
            [
                ("id2/p".to_string(), "k".to_string()),
                ("l".to_string(), "k".to_string())
            ]
        );
    }

    #[test]
    fn a_probe_inside_a_clause_sees_its_binders() {
        let (cb, m) = map_of(&format!("{STATE}{RUN}"), "run");
        let n = node_at(&m, "run/body/fn-body/clause[1]/clause-body");
        let mut root = m.expr(0).clone();
        let steps = m.steps(n);
        assert!(super::replace_at(&mut root, &steps, |_| {
            alang_syntax::Expr::Lit(alang_syntax::Lit::Int(9))
        }));
        let alang_syntax::Expr::Fn(_, b) = &root else {
            panic!()
        };
        let alang_syntax::Expr::Handle(h) = &**b else {
            panic!()
        };
        assert_eq!(
            h.clauses[1].body,
            alang_syntax::Expr::Lit(alang_syntax::Lit::Int(9))
        );
        let (gh, gi) = cb.eval_context().unwrap().resolver().term("run").unwrap();
        let cx = cb.eval_context().unwrap();
        let p = cb
            .debug_probe(&cx, crate::ProbeAt::Member(gh, gi), n, "(+ s 1)")
            .unwrap_or_else(|d| panic!("{d:#?}"));
        assert_eq!(p.type_text, "Int");
        let names: Vec<&str> = p.scope.iter().map(|(_, n, _)| n.as_str()).collect();
        assert_eq!(names, ["s", "k"]);
    }

    #[test]
    fn nodes_at_finds_every_node_of_a_path() {
        let (cb, _) = map_of(
            "(def g (fn (n) n))\n(def f (fn (x) (if (< x 2) (g x) x)))",
            "f",
        );
        let m = term_map(&cb, "f");
        let ns = m.nodes_at("f/body/fn-body/then");
        assert!(!ns.is_empty());
        assert!(
            ns.iter()
                .all(|n| m.path(*n).to_string() == "f/body/fn-body/then")
        );
        assert!(m.nodes_at("f/body/fn-body/nope").is_empty());
        // `(< x 2)` is a spine of two applications at one path.
        assert_eq!(m.nodes_at("f/body/fn-body/cond").len(), 2);
        assert_eq!(
            m.paths_under("f/body/fn-body", 8),
            [
                "f/body/fn-body/cond",
                "f/body/fn-body/then",
                "f/body/fn-body/else"
            ]
        );
        assert_eq!(
            m.paths_under("f/body/fn-body/else", 8),
            ["f/body/fn-body/else"]
        );
        assert_eq!(m.paths_under("f/body/fn-body", 2).len(), 2);
    }

    #[test]
    fn a_break_path_resolves_to_its_member_and_nodes() {
        use crate::BreakAt;
        let (cb, _) = map_of("(def f (fn (x) (if (< x 2) x (+ x 1))))", "f");
        let cx = cb.eval_context().unwrap();
        let t = cb
            .debug_break_at(&cx, "f/body/fn-body/else/arg[1]")
            .unwrap();
        assert_eq!(t.member, cx.resolver().term("f").unwrap());
        assert_eq!(t.name, "f");
        let BreakAt::Nodes(ns) = &t.at else {
            panic!("{:?}", t.at)
        };
        assert!(!ns.is_empty());
        assert_eq!(t.node, ns[0]);
        let entry = cb.debug_break_at(&cx, "f").unwrap();
        assert_eq!(entry.at, BreakAt::Entry);
        let m = term_map(&cb, "f");
        assert_eq!(m.path(entry.node).to_string(), "f/body/fn-body");
        let e = cb.debug_break_at(&cx, "f/body/fn-body/elze").unwrap_err();
        assert_eq!(e[0].code, "debug.no_path");
        assert!(
            e[0].hint
                .as_deref()
                .unwrap()
                .contains("f/body/fn-body/else"),
            "{e:?}"
        );
        assert_eq!(
            cb.debug_break_at(&cx, "nope/body").unwrap_err()[0].code,
            "store.not_found"
        );
        let e = cb.debug_break_at(&cx, "expr/arg[0]").unwrap_err();
        assert_eq!(e[0].code, "debug.no_path");
        assert!(e[0].hint.as_deref().unwrap().contains("calls"), "{e:?}");
    }

    #[test]
    fn a_break_path_keeps_the_outermost_nodes_and_leading_lambdas_are_the_entry() {
        use crate::BreakAt;
        let (cb, m) = map_of(
            "(def g (fn (a b) a))\n(def f (fn (x y) (let ((p (g x 1)) (q y)) (g p q))))",
            "f",
        );
        let cx = cb.eval_context().unwrap();
        // The leading lambdas are the function itself: its entry.
        let t = cb.debug_break_at(&cx, "f/body").unwrap();
        assert_eq!(t.at, BreakAt::Entry);
        assert_eq!(t.node, m.nodes_at("f/body/fn-body")[0]);
        // The two lets and the two applications of a spine: only the outermost of each.
        for path in ["f/body/fn-body", "f/body/fn-body/bind[0]"] {
            let t = cb.debug_break_at(&cx, path).unwrap();
            let all = m.nodes_at(path);
            assert_eq!(all.len(), 2, "{path}");
            assert_eq!(t.at, BreakAt::Nodes(vec![all[0]]), "{path}");
            assert_eq!(t.node, all[0]);
        }
        // A nested lambda is evaluated (its closure built), so it is a path of its own.
        let (cb, _) = map_of("(def f (fn (x) (let ((k (fn (y) y))) (k x))))", "f");
        let cx = cb.eval_context().unwrap();
        let t = cb.debug_break_at(&cx, "f/body/fn-body/bind[0]").unwrap();
        assert!(matches!(t.at, BreakAt::Nodes(_)), "{t:?}");
    }

    #[test]
    fn a_break_path_names_a_spec_property_or_a_slashed_name_by_its_longest_prefix() {
        use crate::BreakAt;
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(spec inc : (-> Int Int) (prop up (fn (n) (< n (inc n)))))\n\
             (def inc (fn (x) (+ x 1)))\n(def inc/twice (fn (x) (inc (inc x))))",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
        let cx = cb.eval_context().unwrap();
        let p = cb.props().unwrap().into_iter().next().unwrap();
        let t = cb
            .debug_break_at(&cx, "inc/up/body/fn-body/arg[1]")
            .unwrap();
        assert_eq!(t.member, (p.member.hash, p.member.idx));
        assert_eq!(t.name, "inc/up");
        assert!(matches!(t.at, BreakAt::Nodes(_)), "{t:?}");
        // The property's wrapper and its function are its entry.
        for path in ["inc/up", "inc/up/body"] {
            assert_eq!(cb.debug_break_at(&cx, path).unwrap().at, BreakAt::Entry);
        }
        let t = cb.debug_break_at(&cx, "inc/twice/body/fn-body").unwrap();
        assert_eq!(t.name, "inc/twice");
        assert_eq!(t.member, cx.resolver().term("inc/twice").unwrap());
        let t = cb.debug_break_at(&cx, "inc/body/fn-body/arg[1]").unwrap();
        assert_eq!(t.name, "inc");
        let e = cb.debug_break_at(&cx, "inc/up/body/nope").unwrap_err();
        assert_eq!(e[0].code, "debug.no_path");
        assert!(e[0].message.contains("`inc/up`"), "{e:?}");
    }

    #[test]
    fn quoted_and_splice_generated_paths_are_refused() {
        use crate::BreakAt;
        let (cb, _) = map_of(
            "(def two (quote 2))\n(def f (fn (x) (quote (+ (splice (if x two two)) 1))))\n\
             (def k (splice two))",
            "f",
        );
        let cx = cb.eval_context().unwrap();
        // The quotation itself is built when `f` runs; the code in it never runs.
        let t = cb.debug_break_at(&cx, "f/body/fn-body").unwrap();
        assert!(matches!(t.at, BreakAt::Nodes(_)), "{t:?}");
        let e = cb.debug_break_at(&cx, "f/body/fn-body/quoted").unwrap_err();
        assert_eq!(e[0].code, "debug.no_path");
        assert!(e[0].hint.as_deref().unwrap().contains("splice"), "{e:?}");
        // A splice in it, and what it splices, run when the quotation is built.
        for path in [
            "f/body/fn-body/quoted/arg[0]",
            "f/body/fn-body/quoted/arg[0]/spliced",
            "f/body/fn-body/quoted/arg[0]/spliced/cond",
        ] {
            let t = cb.debug_break_at(&cx, path).unwrap();
            assert!(matches!(t.at, BreakAt::Nodes(_)), "{path}: {t:?}");
        }
        // A definition generated by its splice is lowered from the expansion: only its entry.
        for path in ["k", "k/body"] {
            assert_eq!(cb.debug_break_at(&cx, path).unwrap().at, BreakAt::Entry);
        }
        let e = cb.debug_break_at(&cx, "k/body/spliced").unwrap_err();
        assert_eq!(e[0].code, "debug.no_path");
        assert!(e[0].hint.as_deref().unwrap().contains("`k`"), "{e:?}");
    }

    #[test]
    fn a_long_let_chain_does_not_overflow() {
        use crate::hir::HCore;
        use alang_syntax::{Expr, Lit};
        let n = 5000;
        let binds: Vec<(String, Expr)> = (0..n)
            .map(|i| (format!("v{i}"), Expr::Lit(Lit::Int(i))))
            .collect();
        let e = Expr::Let(binds, Box::new(Expr::Lit(Lit::Int(0))));
        let mut h = HCore::Lit(Lit::Int(0));
        for i in (0..n).rev() {
            h = HCore::Let {
                tparams: vec![],
                value: Box::new(HCore::Lit(Lit::Int(i))),
                body: Box::new(h),
            };
        }
        let m = super::SourceMap::build(
            "big",
            alang_syntax::AstPath::root("big"),
            e,
            &h,
            &super::NoEffects,
        )
        .unwrap();
        assert_eq!(m.len(), 2 * n as usize + 1);
        let last = m.len() as u32 - 1;
        assert_eq!(m.scope(last).len(), n as usize);
        assert_eq!(m.path(last).to_string(), "big/let-body");
        assert_eq!(m.outermost(last - 2), 0);
        // Dropping a deep HCore recurses; keep the test about the walk.
        std::mem::forget(h);
    }
}
