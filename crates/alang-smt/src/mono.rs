//! The fragment check and monomorphisation (A1–A6): everything a property reaches, checked to be
//! pure, total and first-order, and rewritten into a small typed first-order IR with one copy of
//! each function and data type per instance. The IR is what the encoder (Task 3) works from.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use alang_store::{
    Codebase, HCore, HCtor, HData, HDef, HPat, HTy, Hash, MemberRef, NodeId, SourceMap, TermRef,
    TyRef,
};
use alang_syntax::{Diagnostic, Lit};

/// An index into [`Program::datas`].
pub type DataId = usize;
/// An index into [`Program::funs`].
pub type FunId = usize;
/// An index into [`Program::sites`].
pub type SiteId = usize;

/// A fragment type: a builtin scalar or a data instance.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MTy {
    /// alang's 63-bit signed integer.
    Int,
    Bool,
    /// A Unicode scalar value.
    Char,
    Unit,
    /// A data instance.
    Data(DataId),
}

/// A constructor of a data instance.
#[derive(Debug, Clone)]
pub struct MCtor {
    /// Declaration index in the data type (`HData.ctors` position): compare order (A7).
    pub index: u32,
    /// The stored constructor name (relative to its type's namespace).
    pub name: String,
    pub fields: Vec<MTy>,
}

/// A data type at one instance (A4).
#[derive(Debug, Clone)]
pub struct MData {
    /// The data member (group hash, index) and the instance arguments.
    pub member: (Hash, u32),
    pub args: Vec<MTy>,
    /// `List<Int>` (A9), before mangling.
    pub display: String,
    /// Only the constructors of this instance (A4), in declaration order.
    pub ctors: Vec<MCtor>,
    /// Whether the instance is a value sort (A4): an input, parameter, result, let, scrutinee or
    /// constructed value has it, or a field of one does. When false it is only a type argument
    /// (a GADT index such as `Z` in `Vec<Z,Int>`, or a phantom), may have no constructors, and
    /// is never declared.
    pub sort: bool,
}

/// A whitelisted builtin that cannot fault (A3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prim {
    Add,
    Sub,
    Mul,
    Lt,
    Le,
    Gt,
    Ge,
    Not,
    CharToInt,
}

/// `/` or `%` (A1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DivOp {
    Div,
    Rem,
}

/// A division site (A1): which function body holds it (None = the property body) and where.
#[derive(Debug, Clone)]
pub struct Site {
    pub fun: Option<FunId>,
    /// `PATH: TEXT` from the member's source map (`halve/body/fn-body: (/ n 2)`), or the
    /// member's name when it has none.
    pub path: String,
}

/// A first-order expression.
#[derive(Debug, Clone)]
pub enum MExpr {
    Int(i64),
    Bool(bool),
    Char(char),
    Unit,
    /// A de Bruijn index over the enclosing function's binders (parameters, lets, match
    /// binders), 0 = innermost, as in HCore.
    Var(u32),
    Call(FunId, Vec<MExpr>),
    Prim(Prim, Vec<MExpr>),
    /// `/` or `%` (A1): dividend, divisor.
    Div(DivOp, SiteId, Box<MExpr>, Box<MExpr>),
    Eq(MTy, Box<MExpr>, Box<MExpr>),
    Compare(MTy, Box<MExpr>, Box<MExpr>),
    /// A constructor by its position in `MData::ctors`.
    Ctor(DataId, usize, Vec<MExpr>),
    Let(MTy, Box<MExpr>, Box<MExpr>),
    If(Box<MExpr>, Box<MExpr>, Box<MExpr>),
    /// Live arms only (A8); `MTy` is the scrutinee's type.
    Match(MTy, Box<MExpr>, Vec<(MPat, MExpr)>),
}

/// A pattern. `Ctor` names a constructor by its position in `MData::ctors`; binders are numbered
/// left to right, as `pattern_binders` counts them.
#[derive(Debug, Clone)]
pub enum MPat {
    /// `_`: matches anything, binds nothing.
    Wild,
    /// A variable: matches anything and binds it.
    Bind,
    /// A literal: matches that value.
    Int(i64),
    Bool(bool),
    Char(char),
    Unit,
    /// A constructor (its position in `MData::ctors`) and its field patterns.
    Ctor(DataId, usize, Vec<MPat>),
}

/// A function at one instance.
#[derive(Debug, Clone)]
pub struct MFun {
    pub member: MemberRef,
    pub inst: Vec<MTy>,
    /// `term_name` plus `<args>` when polymorphic (A9).
    pub display: String,
    pub params: Vec<MTy>,
    pub ret: MTy,
    pub body: MExpr,
}

/// A property (or closed expression) and everything it reaches, monomorphised.
#[derive(Debug, Clone)]
pub struct Program {
    pub datas: Vec<MData>,
    pub funs: Vec<MFun>,
    /// The property's inputs (or none, for `closed`) and its body, of type `ret`.
    pub params: Vec<MTy>,
    pub ret: MTy,
    pub body: MExpr,
    /// Every division site, in walk order (A1).
    pub sites: Vec<Site>,
    /// Assumed-total members reached (A2), sorted by name, deduplicated.
    pub assumed: Vec<(String, MemberRef)>,
}

/// Why a property is not attempted: the reason text, e.g. `uses String in lib.std.string.split`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotAttempted(pub String);

/// A4's caps.
const MAX_DATAS: usize = 64;
const MAX_FUNS: usize = 256;

type R<T> = Result<T, NotAttempted>;

fn internal(d: Diagnostic) -> NotAttempted {
    NotAttempted(format!("internal: {}", d.message))
}

fn no(why: impl Into<String>) -> NotAttempted {
    NotAttempted(why.into())
}

fn fn_value(who: &str) -> NotAttempted {
    no(format!("uses a function value in {who}"))
}

fn cannot_follow(who: &str) -> NotAttempted {
    no(format!("types it cannot follow in {who}"))
}

fn unsupported(who: &str) -> NotAttempted {
    no(format!("uses an unsupported construct in {who}"))
}

/// A property (A2–A6): `name` names the property itself in reasons. `implementation` is a spec
/// property's subject, substituted for its `self` parameter (A6).
///
/// The walk recurses over the body (several KiB per nesting level in debug builds), so call it
/// on a thread with a [`crate::STACK`]-sized stack (256 MiB, `alang_interp::RUN_STACK`).
pub fn property(
    cb: &Codebase,
    prop: MemberRef,
    name: &str,
    implementation: Option<MemberRef>,
) -> Result<Program, NotAttempted> {
    let mut m = Mono::new(cb)?;
    let (defs, i) = m.def(prop)?;
    let def = &defs[i];
    m.effects(prop, def, name)?;
    let mut b = Body::new(
        Some(prop),
        None,
        name,
        ints(def.scheme.first_order.len()),
        &def.body,
    );
    let mut scope = Vec::new();
    let mut e = &def.body;
    if let Some(imp) = implementation {
        let HCore::Lam { body, .. } = e else {
            return Err(cannot_follow(name));
        };
        let idefs = m.terms(imp.hash)?;
        let idef = idefs
            .get(imp.idx as usize)
            .ok_or_else(|| no("internal: implementation member index out of range"))?;
        scope.push(Entry::Alias(imp, ints(idef.scheme.first_order.len())));
        e = body;
    }
    let mut params = Vec::new();
    loop {
        match e {
            HCore::Lam { param_ty, body } => {
                let t = m.ty(param_ty, &b.subst, None, name)?;
                m.sort(&t, name)?;
                scope.push(Entry::Val(t.clone()));
                params.push(t);
                e = body;
            }
            // The spec wrapper binds the subject again before the inputs (`with_self`).
            HCore::Let {
                tparams,
                value,
                body,
            } if tparams.is_empty() => match m.alias(&scope, value) {
                Some(alias) => {
                    scope.push(alias);
                    e = body;
                }
                None => break,
            },
            _ => break,
        }
    }
    let (body, ret) = m.expr(&mut b, e, &mut scope)?;
    if ret != MTy::Bool {
        return Err(cannot_follow(name));
    }
    m.reached.entry(prop).or_default().extend(b.callees);
    m.finish(params, ret, body)
}

/// A closed expression (`cx.convert`ed), for the agreement suite: the same checks except its own
/// effects (A1: closed rows may use `/`), with no params.
///
/// The walk recurses over the body (several KiB per nesting level in debug builds), so call it
/// on a thread with a [`crate::STACK`]-sized stack (256 MiB, `alang_interp::RUN_STACK`).
#[doc(hidden)]
pub fn closed(cb: &Codebase, def: &HDef) -> Result<Program, NotAttempted> {
    let mut m = Mono::new(cb)?;
    let mut b = Body::new(
        None,
        None,
        "expr",
        ints(def.scheme.first_order.len()),
        &def.body,
    );
    let (body, ret) = m.expr(&mut b, &def.body, &mut Vec::new())?;
    m.sort(&ret, "expr")?;
    m.finish(Vec::new(), ret, body)
}

fn ints(n: usize) -> Vec<MTy> {
    vec![MTy::Int; n]
}

/// A binder in scope: a value of a fragment type, or a spec's subject (A6), a function that is
/// only ever called.
#[derive(Debug, Clone)]
enum Entry {
    Val(MTy),
    Alias(MemberRef, Vec<MTy>),
}

/// The body being walked: the member it belongs to (None for a closed expression), the function
/// instance (None for the property body), the name reasons use, and the instance's substitution
/// for the definition-wide `Gen`s.
struct Body<'d> {
    member: Option<MemberRef>,
    fun: Option<FunId>,
    who: String,
    subst: Vec<MTy>,
    root: &'d HCore,
    /// The node index of each node, and the source map, built on the first division site.
    located: Option<(HashMap<*const HCore, NodeId>, Option<SourceMap>)>,
    /// Members of other groups this body calls.
    callees: Vec<MemberRef>,
}

impl<'d> Body<'d> {
    fn new(
        member: Option<MemberRef>,
        fun: Option<FunId>,
        who: &str,
        subst: Vec<MTy>,
        root: &'d HCore,
    ) -> Self {
        Body {
            member,
            fun,
            who: who.to_string(),
            subst,
            root,
            located: None,
            callees: Vec::new(),
        }
    }

    fn group(&self) -> Option<Hash> {
        self.member.map(|m| m.hash)
    }
}

/// How a call instantiates its callee: the stored instantiation (in the caller's `Gen`s), or
/// an instance already in fragment types (a spec's subject).
enum Inst<'e> {
    Stored(&'e [HTy]),
    Mono(Vec<MTy>),
}

/// The whitelisted builtins (A3) and their arities.
enum Builtin {
    Prim(Prim, usize),
    Div(DivOp),
    Eq,
    Compare,
}

impl Builtin {
    /// The number of arguments it takes.
    fn arity(&self) -> usize {
        match self {
            Builtin::Prim(_, n) => *n,
            Builtin::Div(_) | Builtin::Eq | Builtin::Compare => 2,
        }
    }
}

fn builtin(name: &str) -> Option<Builtin> {
    use Builtin as B;
    Some(match name {
        "+" => B::Prim(Prim::Add, 2),
        "-" => B::Prim(Prim::Sub, 2),
        "*" => B::Prim(Prim::Mul, 2),
        "<" => B::Prim(Prim::Lt, 2),
        "<=" => B::Prim(Prim::Le, 2),
        ">" => B::Prim(Prim::Gt, 2),
        ">=" => B::Prim(Prim::Ge, 2),
        "not" => B::Prim(Prim::Not, 1),
        "char->int" => B::Prim(Prim::CharToInt, 1),
        "/" => B::Div(DivOp::Div),
        "%" => B::Div(DivOp::Rem),
        "eq" => B::Eq,
        "compare" => B::Compare,
        _ => return None,
    })
}

/// The canonical label order; keep in sync with `alang_types::Labels::NAMED`. Other labels (V7)
/// sort after, by name.
fn label_rank(l: &str) -> usize {
    ["io", "st", "exn", "div", "async"]
        .iter()
        .position(|n| *n == l)
        .unwrap_or(usize::MAX)
}

/// A member's builtin labels (A2): its own effects plus every builtin label on its scheme's
/// result spine, in canonical order.
fn labels(def: &HDef) -> Vec<String> {
    let mut out = def.effects.clone();
    let mut t = &def.scheme.ty;
    while let HTy::Fun(_, row, r) = t {
        if let HTy::Row(ls, _, _) = &**row {
            out.extend(ls.iter().cloned());
        }
        t = r;
    }
    out.sort_by(|a, b| label_rank(a).cmp(&label_rank(b)).then(a.cmp(b)));
    out.dedup();
    out
}

/// The first user effect (V7) on a member's result-spine rows, if any.
fn user_label(def: &HDef) -> Option<Hash> {
    let mut t = &def.scheme.ty;
    while let HTy::Fun(_, row, r) = t {
        if let HTy::Row(_, us, _) = &**row
            && let Some(l) = us.first()
        {
            return Some(l.effect);
        }
        t = r;
    }
    None
}

/// The number of leading `Lam`s.
fn arity(e: &HCore) -> usize {
    let mut n = 0;
    let mut e = e;
    while let HCore::Lam { body, .. } = e {
        n += 1;
        e = body;
    }
    n
}

/// The walk's state: loaded groups, the instance tables being built, and what A1/A2 record.
struct Mono<'a> {
    cb: &'a Codebase,
    term_groups: HashMap<Hash, Rc<Vec<HDef>>>,
    data_groups: HashMap<Hash, Rc<Vec<HData>>>,
    names: HashMap<MemberRef, String>,
    datas: Vec<MData>,
    data_ix: HashMap<(Hash, u32, Vec<MTy>), DataId>,
    /// Data instances established as value sorts (A4: constructors and finite values).
    sorts: Vec<bool>,
    funs: Vec<MFun>,
    fun_ix: HashMap<(MemberRef, Vec<MTy>), FunId>,
    /// Instances registered while walking the current body, to fill after it (depth first).
    fresh: Vec<FunId>,
    /// Active (non-stale) assumptions: member → assumption name.
    active: HashMap<MemberRef, String>,
    assumed: Vec<(String, MemberRef)>,
    sites: Vec<Site>,
    /// `div` members whose label may come from a callee in another group (A2): decided at the
    /// end, when the reached callees are known.
    /// A `div` here is never accepted: deferring it only lets the reason name the member the
    /// label comes from rather than a caller that inherited it.
    div_pending: Vec<(MemberRef, String)>,
    /// Members whose effects were checked (once per member, not per instance).
    effects_done: HashSet<MemberRef>,
    /// Each member's reached callees in other groups.
    reached: HashMap<MemberRef, Vec<MemberRef>>,
}

impl<'a> Mono<'a> {
    fn new(cb: &'a Codebase) -> R<Self> {
        let active = cb
            .assumptions()
            .map_err(internal)?
            .into_iter()
            .filter(|a| !a.stale)
            .map(|a| (a.at, a.name))
            .collect();
        Ok(Mono {
            cb,
            term_groups: HashMap::new(),
            data_groups: HashMap::new(),
            names: HashMap::new(),
            datas: Vec::new(),
            data_ix: HashMap::new(),
            sorts: Vec::new(),
            funs: Vec::new(),
            fun_ix: HashMap::new(),
            fresh: Vec::new(),
            active,
            assumed: Vec::new(),
            sites: Vec::new(),
            div_pending: Vec::new(),
            effects_done: HashSet::new(),
            reached: HashMap::new(),
        })
    }

    fn terms(&mut self, h: Hash) -> R<Rc<Vec<HDef>>> {
        if let Some(g) = self.term_groups.get(&h) {
            return Ok(g.clone());
        }
        let g = Rc::new(self.cb.term_group(&h).map_err(internal)?);
        self.term_groups.insert(h, g.clone());
        Ok(g)
    }

    fn datas_of(&mut self, h: Hash) -> R<Rc<Vec<HData>>> {
        if let Some(g) = self.data_groups.get(&h) {
            return Ok(g.clone());
        }
        let g = Rc::new(self.cb.data_group(&h).map_err(internal)?);
        self.data_groups.insert(h, g.clone());
        Ok(g)
    }

    fn term_name(&mut self, m: MemberRef) -> R<String> {
        if let Some(n) = self.names.get(&m) {
            return Ok(n.clone());
        }
        let n = self.cb.term_name(&m.hash, m.idx).map_err(internal)?;
        self.names.insert(m, n.clone());
        Ok(n)
    }

    fn def(&mut self, m: MemberRef) -> R<(Rc<Vec<HDef>>, usize)> {
        let g = self.terms(m.hash)?;
        if m.idx as usize >= g.len() {
            return Err(no("internal: member index out of range"));
        }
        Ok((g, m.idx as usize))
    }

    /// Whether member `m` has an unassumed `div`.
    fn diverges(&mut self, m: MemberRef) -> R<bool> {
        if self.active.contains_key(&m) {
            return Ok(false);
        }
        let (g, i) = self.def(m)?;
        Ok(labels(&g[i]).iter().any(|l| l == "div"))
    }

    /// A2 for member `m`, named `who` in reasons.
    fn effects(&mut self, m: MemberRef, def: &HDef, who: &str) -> R<()> {
        if !self.effects_done.insert(m) {
            return Ok(());
        }
        for l in labels(def) {
            match l.as_str() {
                "io" => return Err(no(format!("does io in {who}"))),
                "st" => return Err(no(format!("uses st in {who}"))),
                // A1: only `/` and `%`, which get definedness obligations.
                "exn" => {}
                "div" => {
                    if let Some(n) = self.active.get(&m) {
                        self.assumed.push((n.clone(), m));
                    } else if self.calls_divergent(m.hash, &def.body)? {
                        // The label may be inherited: the callee is the one to name.
                        self.div_pending.push((m, who.to_string()));
                    } else {
                        return Err(no(format!("may not terminate: {who}")));
                    }
                }
                "async" => return Err(no(format!("uses async in {who}"))),
                other => return Err(no(format!("uses effect {other} in {who}"))),
            }
        }
        // User effects (V7) sort after the builtin labels.
        if let Some(e) = user_label(def) {
            return Err(self.uses_effect(&e, who));
        }
        Ok(())
    }

    /// `uses effect E in WHO`, E the effect's current name (or `effect#hash` without one).
    fn uses_effect(&self, effect: &Hash, who: &str) -> NotAttempted {
        let name = self
            .cb
            .effect_ops(effect)
            .map(|(n, _)| n)
            .unwrap_or_else(|_| format!("effect#{}", effect.short()));
        no(format!("uses effect {name} in {who}"))
    }

    /// `uses a type with effect parameters (T) in WHO`.
    fn effect_params(&self, h: Hash, i: u32, who: &str) -> NotAttempted {
        let name = self
            .cb
            .data_name(&h, i)
            .unwrap_or_else(|_| format!("{}:{i}", h.short()));
        no(format!(
            "uses a type with effect parameters ({name}) in {who}"
        ))
    }

    /// Whether `body` (of group `own`) refers to a member of another group with unassumed `div`.
    fn calls_divergent(&mut self, own: Hash, body: &HCore) -> R<bool> {
        for n in body.preorder() {
            if let HCore::Ref {
                target: TermRef::Def { group, index },
                ..
            } = n
                && *group != own
                && self.diverges(MemberRef {
                    hash: *group,
                    idx: *index,
                })?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Fills the function instances still to do (depth first, in first-reference order), then
    /// settles `div` and assembles the program.
    fn finish(mut self, params: Vec<MTy>, ret: MTy, body: MExpr) -> R<Program> {
        let mut stack: Vec<FunId> = self.fresh.drain(..).rev().collect();
        while let Some(f) = stack.pop() {
            self.fill(f)?;
            stack.extend(self.fresh.drain(..).rev());
        }
        // The first pending member with no divergent reached callee is where `div` comes
        // from; there is one while groups are SCCs, but name the first pending one regardless.
        let pending = std::mem::take(&mut self.div_pending);
        if let Some((_, first)) = pending.first() {
            for (m, who) in &pending {
                let mut inherited = false;
                for c in self.reached.get(m).cloned().unwrap_or_default() {
                    if self.diverges(c)? {
                        inherited = true;
                        break;
                    }
                }
                if !inherited {
                    return Err(no(format!("may not terminate: {who}")));
                }
            }
            return Err(no(format!("may not terminate: {first}")));
        }
        for (d, sort) in self.datas.iter_mut().zip(&self.sorts) {
            d.sort = *sort;
        }
        let mut assumed = self.assumed;
        assumed.sort();
        assumed.dedup();
        Ok(Program {
            datas: self.datas,
            funs: self.funs,
            params,
            ret,
            body,
            sites: self.sites,
            assumed,
        })
    }

    /// Walks function instance `f`'s body.
    fn fill(&mut self, f: FunId) -> R<()> {
        let m = self.funs[f].member;
        let who = self.term_name(m)?;
        let (g, i) = self.def(m)?;
        let def = &g[i];
        self.effects(m, def, &who)?;
        let mut b = Body::new(Some(m), Some(f), &who, self.funs[f].inst.clone(), &def.body);
        let mut scope = Vec::new();
        let mut e = &def.body;
        while let HCore::Lam { param_ty, body } = e {
            let t = self.ty(param_ty, &b.subst, None, &who)?;
            if self.funs[f].params.get(scope.len()) != Some(&t) {
                return Err(cannot_follow(&who));
            }
            scope.push(Entry::Val(t));
            e = body;
        }
        let (body, t) = self.expr(&mut b, e, &mut scope)?;
        if t != self.funs[f].ret {
            return Err(cannot_follow(&who));
        }
        self.funs[f].body = body;
        self.reached.entry(m).or_default().extend(b.callees);
        Ok(())
    }

    /// `t` as A9 displays it (`Int`, `List<Int>`).
    fn display(&self, t: &MTy) -> String {
        match t {
            MTy::Int => "Int".into(),
            MTy::Bool => "Bool".into(),
            MTy::Char => "Char".into(),
            MTy::Unit => "Unit".into(),
            MTy::Data(d) => self.datas[*d].display.clone(),
        }
    }

    /// `name`, plus `<args>` when there are any.
    fn with_args(&self, name: &str, args: &[MTy]) -> String {
        if args.is_empty() {
            return name.to_string();
        }
        let a: Vec<String> = args.iter().map(|t| self.display(t)).collect();
        format!("{name}<{}>", a.join(","))
    }

    /// A4: the fragment type of `t` under `subst`; `group` resolves `TyRef::Local` inside a data
    /// group.
    fn ty(&mut self, t: &HTy, subst: &[MTy], group: Option<Hash>, who: &str) -> R<MTy> {
        match t {
            HTy::Gen(i) => subst
                .get(*i as usize)
                .cloned()
                .ok_or_else(|| cannot_follow(who)),
            HTy::Con(TyRef::Builtin(n), args) => match (n.as_str(), args.is_empty()) {
                ("Int", true) => Ok(MTy::Int),
                ("Bool", true) => Ok(MTy::Bool),
                ("Char", true) => Ok(MTy::Char),
                ("Unit", true) => Ok(MTy::Unit),
                _ => Err(no(format!("uses {n} in {who}"))),
            },
            HTy::Con(r @ (TyRef::Data { .. } | TyRef::Local(_)), args) => {
                let (h, i) = match (r, group) {
                    (TyRef::Data { group, index }, _) => (*group, *index),
                    (TyRef::Local(i), Some(g)) => (g, *i),
                    _ => return Err(cannot_follow(who)),
                };
                // A row argument (V7's row parameters) is never a fragment type.
                if args
                    .iter()
                    .any(|a| matches!(a, HTy::Row(..) | HTy::RowGen(_)))
                {
                    return Err(self.effect_params(h, i, who));
                }
                let mut margs = Vec::with_capacity(args.len());
                for a in args {
                    margs.push(self.ty(a, subst, group, who)?);
                }
                self.data(h, i, margs, who).map(MTy::Data)
            }
            HTy::Fun(..) => Err(fn_value(who)),
            #[allow(unreachable_patterns)]
            _ => Err(unsupported(who)),
        }
    }

    /// The data instance `(h, i, args)`, created on first sight with its constructors (A4).
    fn data(&mut self, h: Hash, i: u32, args: Vec<MTy>, who: &str) -> R<DataId> {
        let key = (h, i, args);
        if let Some(d) = self.data_ix.get(&key) {
            return Ok(*d);
        }
        if self.datas.len() >= MAX_DATAS {
            return Err(no("needs too many instances"));
        }
        let (h, i, args) = key;
        let g = self.datas_of(h)?;
        let hd = g
            .get(i as usize)
            .ok_or_else(|| no("internal: data member index out of range"))?;
        if hd.row_params != 0 || hd.ctors.iter().any(|c| c.row_vars != 0) {
            return Err(self.effect_params(h, i, who));
        }
        let name = self.cb.data_name(&h, i).map_err(internal)?;
        let display = self.with_args(&name, &args);
        let id = self.datas.len();
        self.datas.push(MData {
            member: (h, i),
            args: args.clone(),
            display: display.clone(),
            ctors: Vec::new(),
            sort: false,
        });
        self.data_ix.insert((h, i, args.clone()), id);
        self.sorts.push(false);
        self.datas[id].ctors = self.ctors(h, hd, &args, who)?;
        Ok(id)
    }

    /// The constructors of `hd` at `args` whose result unifies with them (GADT equations).
    fn ctors(&mut self, h: Hash, hd: &HData, args: &[MTy], who: &str) -> R<Vec<MCtor>> {
        let mut out = Vec::new();
        for (k, c) in hd.ctors.iter().enumerate() {
            let Some(binds) = self.solve(c, args, h, who)? else {
                continue;
            };
            let Some(binds) = binds.into_iter().collect::<Option<Vec<_>>>() else {
                return Err(no(format!(
                    "uses an existential constructor {} in {who}",
                    c.name
                )));
            };
            let mut fields = Vec::with_capacity(c.fields.len());
            for f in &c.fields {
                fields.push(self.ty(f, &binds, Some(h), who)?);
            }
            out.push(MCtor {
                index: k as u32,
                name: c.name.clone(),
                fields,
            });
        }
        Ok(out)
    }

    /// `c`'s variables from matching its result against `args`, or None if it does not match.
    /// A variable left `None` is not fixed by the match: `c` is existential (A4).
    fn solve(
        &self,
        c: &HCtor,
        args: &[MTy],
        group: Hash,
        who: &str,
    ) -> R<Option<Vec<Option<MTy>>>> {
        if c.result.len() != args.len() {
            return Ok(None);
        }
        let mut binds = vec![None; c.vars as usize];
        for (r, a) in c.result.iter().zip(args) {
            if !self.unify(r, a, &mut binds, Some(group), who)? {
                return Ok(None);
            }
        }
        Ok(Some(binds))
    }

    /// First-order matching of `h` (with `Gen` variables in `binds`) against `m`.
    fn unify(
        &self,
        h: &HTy,
        m: &MTy,
        binds: &mut [Option<MTy>],
        group: Option<Hash>,
        who: &str,
    ) -> R<bool> {
        Ok(match h {
            HTy::Gen(i) => match binds.get_mut(*i as usize) {
                Some(slot @ None) => {
                    *slot = Some(m.clone());
                    true
                }
                Some(Some(b)) => b == m,
                None => false,
            },
            HTy::Con(TyRef::Builtin(n), args) => {
                args.is_empty()
                    && matches!(
                        (n.as_str(), m),
                        ("Int", MTy::Int)
                            | ("Bool", MTy::Bool)
                            | ("Char", MTy::Char)
                            | ("Unit", MTy::Unit)
                    )
            }
            HTy::Con(r @ (TyRef::Data { .. } | TyRef::Local(_)), args) => {
                let want = match (r, group) {
                    (TyRef::Data { group, index }, _) => (*group, *index),
                    (TyRef::Local(i), Some(g)) => (g, *i),
                    _ => return Ok(false),
                };
                let MTy::Data(d) = m else { return Ok(false) };
                let d = &self.datas[*d];
                if d.member != want || d.args.len() != args.len() {
                    return Ok(false);
                }
                for (a, x) in args.iter().zip(&d.args) {
                    if !self.unify(a, x, binds, group, who)? {
                        return Ok(false);
                    }
                }
                true
            }
            // Never a fragment type.
            HTy::Fun(..) | HTy::Row(..) | HTy::RowGen(_) => false,
            #[allow(unreachable_patterns)]
            _ => return Err(unsupported(who)),
        })
    }

    /// A4 for a type used as a value sort (an input, parameter, result, let, scrutinee or
    /// constructed value): it and every data instance its fields reach have constructors, and
    /// each has a finite value. A data instance that is only a type argument (a GADT index such
    /// as `Z` in `Vec<Z,Int>`) is never a sort, so it may be empty.
    fn sort(&mut self, t: &MTy, who: &str) -> R<()> {
        let MTy::Data(root) = t else { return Ok(()) };
        if self.sorts[*root] {
            return Ok(());
        }
        // The instances the fields reach, root first, stopping at established ones.
        let mut seen = vec![*root];
        let mut i = 0;
        while i < seen.len() {
            let d = seen[i];
            i += 1;
            if self.datas[d].ctors.is_empty() {
                return Err(no(format!(
                    "uses the empty type {} in {who}",
                    self.datas[d].display
                )));
            }
            for c in &self.datas[d].ctors {
                for f in &c.fields {
                    if let MTy::Data(x) = f
                        && !self.sorts[*x]
                        && !seen.contains(x)
                    {
                        seen.push(*x);
                    }
                }
            }
        }
        let mut ok: HashMap<DataId, bool> = seen.iter().map(|d| (*d, false)).collect();
        loop {
            let mut changed = false;
            for d in &seen {
                if ok[d] {
                    continue;
                }
                let finite = self.datas[*d].ctors.iter().any(|c| {
                    c.fields.iter().all(|f| match f {
                        MTy::Data(x) => self.sorts[*x] || ok[x],
                        _ => true,
                    })
                });
                if finite {
                    ok.insert(*d, true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if let Some(d) = seen.iter().find(|d| !ok[*d]) {
            return Err(no(format!(
                "uses {}, which has no finite values, in {who}",
                self.datas[*d].display
            )));
        }
        for d in seen {
            self.sorts[d] = true;
        }
        Ok(())
    }

    /// The scope entry de Bruijn `index` names, and its index among value binders.
    fn lookup<'s>(&self, scope: &'s [Entry], index: u32, who: &str) -> R<(&'s Entry, u32)> {
        let pos = scope
            .len()
            .checked_sub(1 + index as usize)
            .ok_or_else(|| cannot_follow(who))?;
        let vals = scope[pos + 1..]
            .iter()
            .filter(|e| matches!(e, Entry::Val(_)))
            .count();
        Ok((&scope[pos], vals as u32))
    }

    /// The alias `value` names, when it is a variable bound to a spec's subject.
    fn alias(&self, scope: &[Entry], value: &HCore) -> Option<Entry> {
        match value {
            HCore::Var { index, .. } => match self.lookup(scope, *index, "") {
                Ok((a @ Entry::Alias(..), _)) => Some(a.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// A literal and its type; String and Float literals are outside the fragment.
    fn lit(&self, l: &Lit, who: &str) -> R<(MExpr, MTy)> {
        Ok(match l {
            Lit::Int(n) => (MExpr::Int(*n), MTy::Int),
            Lit::Bool(b) => (MExpr::Bool(*b), MTy::Bool),
            Lit::Char(c) => (MExpr::Char(*c), MTy::Char),
            Lit::Unit => (MExpr::Unit, MTy::Unit),
            Lit::Str(_) => return Err(no(format!("uses String in {who}"))),
            Lit::Float(_) => return Err(no(format!("uses Float in {who}"))),
            #[allow(unreachable_patterns)]
            _ => return Err(unsupported(who)),
        })
    }

    /// Converts `e`, returning the expression and its synthesised type (A5).
    fn expr(&mut self, b: &mut Body, e: &HCore, scope: &mut Vec<Entry>) -> R<(MExpr, MTy)> {
        match e {
            HCore::Lit(l) => self.lit(l, &b.who),
            HCore::Var { index, .. } => match self.lookup(scope, *index, &b.who)? {
                (Entry::Val(t), k) => Ok((MExpr::Var(k), t.clone())),
                (Entry::Alias(..), _) => Err(fn_value(&b.who)),
            },
            HCore::Ref { .. } | HCore::Builtin { .. } => self.apply(b, e, e, &[], scope),
            HCore::App(..) => {
                let mut args = Vec::new();
                let mut h = e;
                while let HCore::App(f, a) = h {
                    args.push(&**a);
                    h = f;
                }
                args.reverse();
                self.apply(b, e, h, &args, scope)
            }
            HCore::Ctor {
                ty,
                index,
                inst,
                args,
            } => self.ctor(b, ty, *index, inst, args, scope),
            HCore::Lam { .. } => Err(fn_value(&b.who)),
            HCore::Let {
                tparams,
                value,
                body,
            } => {
                if !tparams.is_empty() {
                    return Err(no(format!("uses a polymorphic let in {}", b.who)));
                }
                // A spec's subject bound again (the property wrapper's `let`) stays an alias.
                if let Some(alias) = self.alias(scope, value) {
                    scope.push(alias);
                    let r = self.expr(b, body, scope);
                    scope.pop();
                    return r;
                }
                let (v, t) = self.expr(b, value, scope)?;
                self.sort(&t, &b.who)?;
                scope.push(Entry::Val(t.clone()));
                let r = self.expr(b, body, scope);
                scope.pop();
                let (body, bt) = r?;
                Ok((MExpr::Let(t, Box::new(v), Box::new(body)), bt))
            }
            HCore::If(c, t, f) => {
                let (c, ct) = self.expr(b, c, scope)?;
                let (t, tt) = self.expr(b, t, scope)?;
                let (f, ft) = self.expr(b, f, scope)?;
                if ct != MTy::Bool || tt != ft {
                    return Err(cannot_follow(&b.who));
                }
                Ok((MExpr::If(Box::new(c), Box::new(t), Box::new(f)), tt))
            }
            HCore::Match {
                scrut,
                scrut_ty,
                arms,
            } => {
                let (s, st) = self.expr(b, scrut, scope)?;
                let want = self.ty(scrut_ty, &b.subst, None, &b.who)?;
                self.sort(&want, &b.who)?;
                if st != want {
                    return Err(cannot_follow(&b.who));
                }
                let mut out = Vec::new();
                let mut ty: Option<MTy> = None;
                for (p, body) in arms {
                    let mark = scope.len();
                    let r = match self.pat(b, p, &st, scope) {
                        Ok(Some(mp)) => self.expr(b, body, scope).map(|r| Some((mp, r))),
                        Ok(None) => Ok(None),
                        Err(e) => Err(e),
                    };
                    scope.truncate(mark);
                    let Some((mp, (body, bt))) = r? else {
                        continue;
                    };
                    if ty.as_ref().is_some_and(|t| *t != bt) {
                        return Err(cannot_follow(&b.who));
                    }
                    ty = Some(bt);
                    out.push((mp, body));
                }
                let ty = ty.ok_or_else(|| cannot_follow(&b.who))?;
                Ok((MExpr::Match(st, Box::new(s), out), ty))
            }
            HCore::Quote(_) | HCore::Splice(_) => {
                Err(no(format!("uses quote/splice in {}", b.who)))
            }
            HCore::Op { effect, .. } => Err(self.uses_effect(effect, &b.who)),
            HCore::Handle { .. } => Err(no(format!("uses a handler in {}", b.who))),
            #[allow(unreachable_patterns)]
            _ => Err(unsupported(&b.who)),
        }
    }

    /// Pattern `p` against a scrutinee of type `t`, pushing its binders left to right. None: the
    /// arm is dead at this instance (A8).
    fn pat(&mut self, b: &Body, p: &HPat, t: &MTy, scope: &mut Vec<Entry>) -> R<Option<MPat>> {
        Ok(Some(match p {
            HPat::Wild => MPat::Wild,
            HPat::Bind => {
                scope.push(Entry::Val(t.clone()));
                MPat::Bind
            }
            HPat::Lit(l) => {
                let (e, lt) = self.lit(l, &b.who)?;
                if lt != *t {
                    return Err(cannot_follow(&b.who));
                }
                match e {
                    MExpr::Int(n) => MPat::Int(n),
                    MExpr::Bool(v) => MPat::Bool(v),
                    MExpr::Char(c) => MPat::Char(c),
                    _ => MPat::Unit,
                }
            }
            HPat::Ctor { ty, index, fields } => {
                let MTy::Data(d) = t else {
                    return Err(cannot_follow(&b.who));
                };
                let want = match ty {
                    TyRef::Data { group, index } => (*group, *index),
                    _ => return Err(cannot_follow(&b.who)),
                };
                if self.datas[*d].member != want {
                    return Err(cannot_follow(&b.who));
                }
                let Some(pos) = self.datas[*d].ctors.iter().position(|c| c.index == *index) else {
                    return Ok(None);
                };
                let tys = self.datas[*d].ctors[pos].fields.clone();
                if tys.len() != fields.len() {
                    return Err(cannot_follow(&b.who));
                }
                let mut out = Vec::with_capacity(fields.len());
                for (f, ft) in fields.iter().zip(&tys) {
                    match self.pat(b, f, ft, scope)? {
                        Some(mp) => out.push(mp),
                        None => return Ok(None),
                    }
                }
                MPat::Ctor(*d, pos, out)
            }
            #[allow(unreachable_patterns)]
            _ => return Err(unsupported(&b.who)),
        }))
    }

    fn ctor(
        &mut self,
        b: &mut Body,
        ty: &TyRef,
        index: u32,
        inst: &[HTy],
        args: &[HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let mut margs = Vec::with_capacity(args.len());
        let mut tys = Vec::with_capacity(args.len());
        for a in args {
            let (e, t) = self.expr(b, a, scope)?;
            margs.push(e);
            tys.push(t);
        }
        let TyRef::Data { group, index: di } = ty else {
            return Err(cannot_follow(&b.who));
        };
        let g = self.datas_of(*group)?;
        let hc = g
            .get(*di as usize)
            .and_then(|d| d.ctors.get(index as usize))
            .ok_or_else(|| cannot_follow(&b.who))?;
        if hc.row_vars != 0 || g[*di as usize].row_params != 0 {
            return Err(self.effect_params(*group, *di, &b.who));
        }
        if inst.len() != hc.vars as usize {
            return Err(cannot_follow(&b.who));
        }
        let mut subst = Vec::with_capacity(inst.len());
        for t in inst {
            subst.push(self.ty(t, &b.subst, None, &b.who)?);
        }
        let mut targs = Vec::with_capacity(hc.result.len());
        for r in &hc.result {
            targs.push(self.ty(r, &subst, Some(*group), &b.who)?);
        }
        let d = self.data(*group, *di, targs, &b.who)?;
        self.sort(&MTy::Data(d), &b.who)?;
        let pos = self.datas[d]
            .ctors
            .iter()
            .position(|c| c.index == index)
            .ok_or_else(|| cannot_follow(&b.who))?;
        if self.datas[d].ctors[pos].fields != tys {
            return Err(cannot_follow(&b.who));
        }
        Ok((MExpr::Ctor(d, pos, margs), MTy::Data(d)))
    }

    /// `head` applied to `args` (none for a bare reference); `node` is the outermost node.
    fn apply(
        &mut self,
        b: &mut Body,
        node: &HCore,
        head: &HCore,
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        match head {
            HCore::Builtin { name, inst } => {
                let Some(op) = builtin(name) else {
                    return Err(no(format!("uses `{name}` in {}", b.who)));
                };
                if args.len() != op.arity() {
                    return Err(fn_value(&b.who));
                }
                let (es, ts) = self.args(b, args, scope)?;
                let (want, ret): (Vec<MTy>, MTy) = match &op {
                    Builtin::Prim(Prim::Add | Prim::Sub | Prim::Mul, _) | Builtin::Div(_) => {
                        (vec![MTy::Int; 2], MTy::Int)
                    }
                    Builtin::Prim(Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge, _) => {
                        (vec![MTy::Int; 2], MTy::Bool)
                    }
                    Builtin::Prim(Prim::Not, _) => (vec![MTy::Bool], MTy::Bool),
                    Builtin::Prim(Prim::CharToInt, _) => (vec![MTy::Char], MTy::Int),
                    Builtin::Eq | Builtin::Compare => {
                        let [t] = inst.as_slice() else {
                            return Err(cannot_follow(&b.who));
                        };
                        let t = self.ty(t, &b.subst, None, &b.who)?;
                        let ret = if matches!(op, Builtin::Eq) {
                            MTy::Bool
                        } else {
                            MTy::Int
                        };
                        (vec![t; 2], ret)
                    }
                };
                if ts != want {
                    return Err(cannot_follow(&b.who));
                }
                let e = match op {
                    Builtin::Prim(p, _) => MExpr::Prim(p, es),
                    Builtin::Div(d) => {
                        let site = self.site(b, node);
                        let [x, y]: [MExpr; 2] = es.try_into().expect("two arguments");
                        MExpr::Div(d, site, Box::new(x), Box::new(y))
                    }
                    Builtin::Eq | Builtin::Compare => {
                        let [x, y]: [MExpr; 2] = es.try_into().expect("two arguments");
                        let t = want[0].clone();
                        if matches!(op, Builtin::Eq) {
                            MExpr::Eq(t, Box::new(x), Box::new(y))
                        } else {
                            MExpr::Compare(t, Box::new(x), Box::new(y))
                        }
                    }
                };
                Ok((e, ret))
            }
            HCore::Ref { target, inst } => {
                let m = match target {
                    TermRef::Def { group, index } => MemberRef {
                        hash: *group,
                        idx: *index,
                    },
                    TermRef::Local(i) => MemberRef {
                        hash: b.group().ok_or_else(|| cannot_follow(&b.who))?,
                        idx: *i,
                    },
                };
                self.call(b, m, Inst::Stored(inst), args, scope)
            }
            HCore::Var { index, .. } => match self.lookup(scope, *index, &b.who)? {
                (Entry::Alias(m, inst), _) => {
                    let (m, inst) = (*m, inst.clone());
                    self.call(b, m, Inst::Mono(inst), args, scope)
                }
                (Entry::Val(_), _) => Err(fn_value(&b.who)),
            },
            // Performing an operation, or applying a handler's result.
            HCore::Op { .. } | HCore::Handle { .. } => self.expr(b, head, scope),
            // Applying anything else (a lambda, say) applies a function value.
            _ => Err(fn_value(&b.who)),
        }
    }

    /// Converts each argument, left to right: the expressions and their types.
    fn args(
        &mut self,
        b: &mut Body,
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(Vec<MExpr>, Vec<MTy>)> {
        let mut es = Vec::with_capacity(args.len());
        let mut ts = Vec::with_capacity(args.len());
        for a in args {
            let (e, t) = self.expr(b, a, scope)?;
            es.push(e);
            ts.push(t);
        }
        Ok((es, ts))
    }

    /// A call of member `m` (A3: exactly its arity) at the instance `inst` gives. The arguments
    /// are walked before the arity check, so an offending argument (a lambda passed to `map`) is
    /// the first offender, not the call.
    fn call(
        &mut self,
        b: &mut Body,
        m: MemberRef,
        inst: Inst,
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let (es, ts) = self.args(b, args, scope)?;
        let (g, i) = self.def(m)?;
        let def = &g[i];
        if arity(&def.body) != args.len() {
            return Err(fn_value(&b.who));
        }
        let vars = def.scheme.first_order.len();
        let inst = match inst {
            Inst::Mono(v) => v,
            Inst::Stored(hs) if hs.len() == vars => {
                let mut v = Vec::with_capacity(vars);
                for h in hs {
                    v.push(self.ty(h, &b.subst, None, &b.who)?);
                }
                v
            }
            // A monomorphic use inside its own recursive group: the arguments fix the instance.
            Inst::Stored([]) => {
                let mut binds = vec![None; vars];
                let mut t = &def.scheme.ty;
                for a in &ts {
                    let HTy::Fun(p, _, r) = t else {
                        return Err(cannot_follow(&b.who));
                    };
                    if !self.unify(p, a, &mut binds, None, &b.who)? {
                        return Err(cannot_follow(&b.who));
                    }
                    t = r;
                }
                binds
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| cannot_follow(&b.who))?
            }
            Inst::Stored(_) => return Err(cannot_follow(&b.who)),
        };
        let f = self.instance(m, def, inst)?;
        if self.funs[f].params != ts {
            return Err(cannot_follow(&b.who));
        }
        if Some(m.hash) != b.group() {
            b.callees.push(m);
        }
        let ret = self.funs[f].ret.clone();
        Ok((MExpr::Call(f, es), ret))
    }

    /// Function instance `(m, inst)`, registered (with its signature) on first sight.
    fn instance(&mut self, m: MemberRef, def: &HDef, inst: Vec<MTy>) -> R<FunId> {
        if let Some(f) = self.fun_ix.get(&(m, inst.clone())) {
            return Ok(*f);
        }
        if self.funs.len() >= MAX_FUNS {
            return Err(no("needs too many instances"));
        }
        let name = self.term_name(m)?;
        let mut params = Vec::new();
        let mut t = &def.scheme.ty;
        for _ in 0..arity(&def.body) {
            let HTy::Fun(p, _, r) = t else {
                return Err(cannot_follow(&name));
            };
            let pt = self.ty(p, &inst, None, &name)?;
            self.sort(&pt, &name)?;
            params.push(pt);
            t = r;
        }
        let ret = self.ty(t, &inst, None, &name)?;
        self.sort(&ret, &name)?;
        let f = self.funs.len();
        self.funs.push(MFun {
            member: m,
            display: self.with_args(&name, &inst),
            inst: inst.clone(),
            params,
            ret,
            body: MExpr::Unit,
        });
        self.fun_ix.insert((m, inst), f);
        self.fresh.push(f);
        Ok(f)
    }

    /// Records a division site at `node` of the body being walked (A1).
    fn site(&mut self, b: &mut Body, node: &HCore) -> SiteId {
        let path = match b.member {
            None => b.who.clone(),
            Some(m) => {
                let (nodes, map) = b.located.get_or_insert_with(|| {
                    let nodes = b
                        .root
                        .preorder()
                        .into_iter()
                        .enumerate()
                        .map(|(i, n)| (n as *const HCore, i as NodeId))
                        .collect();
                    (nodes, self.cb.source_map(&m.hash, m.idx).ok())
                });
                match (nodes.get(&(node as *const HCore)), map) {
                    (Some(n), Some(map)) if (*n as usize) < map.len() => format!(
                        "{}: {}",
                        short_path(map.name(), &map.path(*n).to_string()),
                        map.text(*n)
                    ),
                    _ => b.who.clone(),
                }
            }
        };
        self.sites.push(Site { fun: b.fun, path });
        self.sites.len() - 1
    }
}

/// Longest site path kept whole; past it, [`short_path`] abbreviates.
const PATH_WIDTH: usize = 200;

/// `path` (an AST path under member `name`), abbreviated past [`PATH_WIDTH`] to the name, its
/// first 3 and last 3 segments: `name/body/fn-body/then/…/else/else/else`.
#[doc(hidden)]
pub fn short_path(name: &str, path: &str) -> String {
    if path.len() <= PATH_WIDTH {
        return path.to_string();
    }
    let rest = path
        .strip_prefix(name)
        .and_then(|r| r.strip_prefix('/'))
        .unwrap_or(path);
    let segs: Vec<&str> = rest.split('/').collect();
    if segs.len() <= 6 {
        return path.to_string();
    }
    format!(
        "{name}/{}/…/{}",
        segs[..3].join("/"),
        segs[segs.len() - 3..].join("/")
    )
}
