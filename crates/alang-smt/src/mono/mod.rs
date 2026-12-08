//! The fragment check and monomorphisation (A1–A6): everything a property reaches, checked to be
//! pure, total and first-order, and rewritten into a small typed first-order IR with one copy of
//! each function and data type per instance. The IR is what the encoder (`encode.rs`) works from.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque, hash_map};
use std::rc::Rc;

use alang_store::{
    Codebase, HCore, HCtor, HData, HDef, HPat, HRecBind, HTy, Hash, MemberRef, NodeId, PropInfo,
    SourceMap, TermRef, TyRef, pattern_binders,
};
use alang_syntax::{Diagnostic, Lit};

use crate::decode::SVal;

/// An index into [`Program::datas`].
pub type DataId = usize;
/// An index into [`Program::funs`].
pub type FunId = usize;
/// An index into [`Program::sites`].
pub type SiteId = usize;
/// An index into [`Program::calls`] (V6 A12).
pub type CallSiteId = usize;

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

/// What an obligation site (A1, V5.1 item 1) checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SiteKind {
    /// `/` or `%`: the divisor is not zero.
    Div,
    /// `int->char`: the Int is a Unicode scalar value.
    IntToChar,
}

impl SiteKind {
    /// Why a failed obligation of this kind keeps the program not attempted.
    pub fn reason(&self) -> &'static str {
        match self {
            SiteKind::Div => "possible division by zero",
            SiteKind::IntToChar => "possible invalid int->char",
        }
    }
}

/// An obligation site (A1): which function body holds it (None = the property body) and where.
#[derive(Debug, Clone)]
pub struct Site {
    /// What the site checks.
    pub kind: SiteKind,
    pub fun: Option<FunId>,
    /// `PATH: TEXT` from the member's source map (`halve/body/fn-body: (/ n 2)`), or the
    /// member's name when it has none.
    pub path: String,
    /// In an axiom's body (V6 A10): proved safe already, so it has no obligation.
    pub in_axiom: bool,
}

/// A first-order expression.
#[derive(Debug, Clone, PartialEq)]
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
    /// `int->char` (V5.1 item 1): defined when the Int is a Unicode scalar value, which its
    /// site's obligation checks.
    IntToChar(SiteId, Box<MExpr>),
    Eq(MTy, Box<MExpr>, Box<MExpr>),
    Compare(MTy, Box<MExpr>, Box<MExpr>),
    /// A constructor by its position in `MData::ctors`.
    Ctor(DataId, usize, Vec<MExpr>),
    Let(MTy, Box<MExpr>, Box<MExpr>),
    If(Box<MExpr>, Box<MExpr>, Box<MExpr>),
    /// Live arms only (A8); `MTy` is the scrutinee's type.
    Match(MTy, Box<MExpr>, Vec<(MPat, MExpr)>),
    /// A checked call site (V6 A12) around its call: printed as the call itself.
    Site(CallSiteId, Box<MExpr>),
}

/// A pattern. `Ctor` names a constructor by its position in `MData::ctors`; binders are numbered
/// left to right, as `pattern_binders` counts them.
#[derive(Debug, Clone, PartialEq)]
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
    /// `MExpr::Unit` for an opaque function.
    pub body: MExpr,
    /// An abstracted callee (V6 A10): declared, never defined; its props are axioms.
    pub opaque: bool,
    /// A lifted `letrec` member (LR1): the `LetRec`'s node in `member`'s stored body and the
    /// member's position in it. `member` is then the enclosing definition (or property), whose
    /// body holds the member's division and call sites; `inst` is the whole substitution the
    /// member's value is walked under (the enclosing instance's, plus the group's type
    /// parameters), and the leading `params` are the captured outer variables.
    pub lifted: Option<(NodeId, u32)>,
    /// V5.1 P-1: the known function arguments this instance is specialised for, by function
    /// parameter position; empty for an ordinary instance. Its `params` are the captured
    /// values of those arguments (in parameter order), then the non-function parameters.
    pub fns: Vec<(usize, FnKey)>,
    /// V5.1 P-1: a lifted lambda, not a definition's body.
    pub lambda: bool,
    /// V5.1 P-1 (D1): the specialisation depth, 1 + the largest depth its function arguments
    /// carry; 0 for an ordinary instance.
    pub depth: u32,
}

/// V5.1 P-1: a function argument mono knows statically, as its specialisation key gives it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FnKey {
    /// A definition at an instance.
    Named(MemberRef, Vec<MTy>),
    /// A whitelisted builtin (`+`, `eq`, …) at its type instance (`eq`/`compare` only).
    Builtin(String, Vec<MTy>),
    /// A lifted lambda: its function instance.
    Lambda(FunId),
}

/// A callee's proved prop as an axiom (V6 A10): its inputs, and its body with `self` bound to
/// the (opaque) callee, of type Bool.
#[derive(Debug, Clone)]
pub struct Axiom {
    /// The abstracted callee whose interface gave it (V5.1 item 4).
    pub callee: MemberRef,
    pub prop: MemberRef,
    /// `target/prop`.
    pub name: String,
    pub params: Vec<MTy>,
    pub body: MExpr,
}

/// A call in a definition's own body (or a `letrec` member lifted from it, LR1) to a callee
/// with requires rows (V6 A12): what one precondition query per row asks about. In a property
/// program (V5.1 item 3), a call of a function instance (not a copy or a lambda) whose member
/// has requires rows, anywhere in the program: [`Program::obligation_calls`] are those whose
/// rows are assumed, or whose callee is abstracted.
#[derive(Debug, Clone)]
pub struct CallSite {
    /// In a definition's program, the call's AST path below the definition's name
    /// (`body/fn-body` for `back/body/fn-body`), so that it reads right under any name the
    /// member has; empty when it has no source map. In a property program, `PATH: TEXT` as a
    /// [`Site`]'s, or the body's name when it has no source map.
    pub path: String,
    /// The body holding the call: None = the definition's own body, or the property's. In a
    /// definition's program, `Some` is a `letrec` member lifted from its body or from a
    /// lambda in it (LR1).
    pub fun: Option<FunId>,
    /// The called instance.
    pub target: FunId,
    /// In an axiom's body (V6 A10).
    pub in_axiom: bool,
    /// The call's node in the definition's stored body (its `NodeId`, preorder).
    pub node: NodeId,
    /// The callee's name.
    pub callee: String,
    /// Each requires row: its name (`pos`, without the callee's) and its function instance,
    /// instantiated at the arguments' types (unbound type variables at `Unit`). In a property
    /// program, empty unless the site is one of [`Program::obligation_calls`].
    pub requires: Vec<(String, FunId)>,
    /// The arguments' types.
    pub args: Vec<MTy>,
}

/// A property (or closed expression) and everything it reaches, monomorphised.
#[derive(Debug, Clone)]
pub struct Program {
    pub datas: Vec<MData>,
    pub funs: Vec<MFun>,
    /// The property's inputs (or none, for `closed`) and its body, of type `ret`. An opaque
    /// input's is its representation (V5.1 item 2, [`Self::vias`]).
    pub params: Vec<MTy>,
    pub ret: MTy,
    pub body: MExpr,
    /// Every division site, in walk order (A1).
    pub sites: Vec<Site>,
    /// Assumed-total members reached (A2), sorted by name, deduplicated.
    pub assumed: Vec<(String, MemberRef)>,
    /// The abstracted callees' props (V6 A10), in the order they were reached.
    pub axioms: Vec<Axiom>,
    /// The abstracted callees (V6 A6): `(term_name, member)`, sorted, deduplicated.
    pub abstracted: Vec<(String, MemberRef)>,
    /// The checked call sites of a [`definition`]'s own body and of the `letrec` members lifted
    /// from it (V6 A12, LR1), in walk order. For a property, every call of an instance with
    /// requires rows (V5.1 item 3), in walk order.
    pub calls: Vec<CallSite>,
    /// Requires rows a [`definition`]'s obligations and queries assume (V6 A18, A19): `(body,
    /// row instance)`, the row applied to that body's parameters; `None` is the definition's own
    /// body (its own requires), `Some(f)` a callee's (the callee's). For a property (V5.1 item
    /// 3), the rows of each instance with obligation sites outside axioms and with requires
    /// rows, assumed in its own body: always `Some`.
    pub assumes: Vec<(Option<FunId>, FunId)>,
    /// V5.1 item 3: the call sites of the instances a property's obligations assume rows of,
    /// and of abstracted callees with rows (outside axioms), each with one call obligation per
    /// row ([`crate::query::call_obligations`]). Empty for a definition and a closed
    /// expression.
    pub obligation_calls: Vec<CallSiteId>,
    /// V5.1 item 3: the requires rows a property's obligations assume, `(CALLEE/ROW, callee
    /// member, row member)`, sorted, deduplicated: a proof of it holds only while each is still
    /// a current row of that callee member. Empty for a definition and a closed expression.
    pub assumed_rows: Vec<(String, MemberRef, MemberRef)>,
    /// A guarded property's requires guard (V6 A3) over its inputs (V5.1 item 5, R8): the
    /// condition `C` of its body `(if C BODY true)`. A proof of it means nothing when `C` can
    /// never hold. `None` for an unguarded property, a definition and a closed expression.
    pub guard: Option<MExpr>,
    /// V5.1 item 2: for each of [`Self::params`], the opaque type it stands for when it is an
    /// opaque input's representation (the input is its generate-via applied to it), else
    /// None. Empty for a definition and a closed expression.
    pub vias: Vec<Option<Via>>,
}

/// V5.1 item 2: a property input of an opaque type with a generate-via, quantified over the
/// generate-via's input (its representation) instead: for every `r`, `P (f r)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Via {
    /// The opaque data member, whose pseudo-constructor (the generate-via's name) a decoded
    /// representation is wrapped in to replay it.
    pub data: (Hash, u32),
}

/// Why a property is not attempted: the reason text, e.g. `uses String in lib.std.string.split`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotAttempted(pub String);

/// A4's caps.
const MAX_DATAS: usize = 64;
const MAX_FUNS: usize = 256;
/// V5.1 P-1 (D1): the deepest specialised instance attempted.
const MAX_SPEC_DEPTH: u32 = 4;

/// A function instance's identity: its member, its type instance and (V5.1 P-1) the known
/// function arguments it is specialised for.
type InstKey = (MemberRef, Vec<MTy>, Vec<(usize, FnKey)>);
/// A lifted lambda's key (V5.1 P-1): its enclosing instance, the axiom whose walk lifted it,
/// and its `Lam` node ([`Mono::lambda_ix`]).
type LambdaKey = (Option<FunId>, Option<usize>, *const HCore);

type R<T> = Result<T, NotAttempted>;

mod fnval;

use fnval::FnVal;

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

/// What mono may use of a callee's spec (V6): its interface, and its requires rows.
pub trait Specs {
    /// The props usable as axioms for `callee` (A6: already validated), or `None` to inline
    /// it. Asked at most once per callee per program, and only about a callee A6's other
    /// conditions allow (not the subject, not in a mutually recursive group or a requires
    /// row's group, called at its all-`Int` instance from outside its own group).
    fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>>;
    /// `callee`'s current requires rows, `(row name, member)`; empty when it has none.
    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)>;
}

/// No specs: V5's behaviour (everything inlined, no call sites).
pub struct NoSpecs;

impl Specs for NoSpecs {
    fn interface(&mut self, _: MemberRef) -> Option<Vec<PropInfo>> {
        None
    }

    fn requires(&mut self, _: MemberRef) -> Vec<(String, MemberRef)> {
        Vec::new()
    }
}

/// A property (A2–A6): `name` names the property itself in reasons. `implementation` is a spec
/// property's subject, substituted for its `self` parameter (A6). Every callee is inlined
/// ([`NoSpecs`]).
///
/// The walk recurses over the body (several KiB per nesting level in debug builds), so call it
/// on a thread with a [`crate::STACK`]-sized stack (256 MiB, `alang_interp::RUN_STACK`).
pub fn property(
    cb: &Codebase,
    prop: MemberRef,
    name: &str,
    implementation: Option<MemberRef>,
) -> Result<Program, NotAttempted> {
    property_with(cb, prop, name, implementation, &mut NoSpecs)
}

/// [`property`], with `specs` deciding which callees are abstracted (V6 A6): such a callee is
/// an opaque function ([`MFun::opaque`]) and its interface's props are [`Program::axioms`].
///
/// V5.1 item 3 (D3): an instance whose body has obligation sites (outside axioms) and whose
/// member `specs` gives requires rows, each of them in the fragment, has them assumed in its
/// own obligations ([`Program::assumes`]), and every call of it is a call site in
/// [`Program::obligation_calls`]. A call of such an instance inside an axiom's body declines
/// the program. Every call of an abstracted callee with requires rows outside axioms is one
/// too: its proved props may rest on them. Same stack requirement as [`property`].
pub fn property_with(
    cb: &Codebase,
    prop: MemberRef,
    name: &str,
    implementation: Option<MemberRef>,
    specs: &mut dyn Specs,
) -> Result<Program, NotAttempted> {
    let mut m = Mono::new(cb, specs)?;
    m.subject = implementation;
    m.own_requires = true;
    let (params, body) = m.prop_body(prop, name, implementation, None)?;
    m.finish(params, MTy::Bool, body)
}

/// A definition (V6 A12): its parameters (type variables at `Int`), its body and its result
/// type, with every callee inlined, and [`Program::calls`]: each call in its own body (not its
/// callees') to a callee `specs` gives requires rows, wrapped in [`MExpr::Site`]. Only
/// [`Specs::requires`] is asked; nothing is abstracted. `name` names it in reasons.
/// Same stack requirement as [`property`].
pub fn definition(
    cb: &Codebase,
    member: MemberRef,
    name: &str,
    specs: &mut dyn Specs,
) -> Result<Program, NotAttempted> {
    let mut m = Mono::new(cb, specs)?;
    m.inline_only = true;
    let (defs, i) = m.def(member)?;
    let def = &defs[i];
    m.effects(member, def, name)?;
    // No opaque-input check: L1 A4 names only property inputs, and precondition and division
    // findings here are replayed concretely.
    let mut b = Body::new(
        Some(member),
        None,
        name,
        ints(def.scheme.first_order.len()),
        &def.body,
    );
    b.calls = true;
    let mut scope = Vec::new();
    let mut params = Vec::new();
    let mut e = &def.body;
    while let HCore::Lam { param_ty, body } = e {
        let t = m.ty(param_ty, &b.subst, None, name)?;
        m.sort(&t, name)?;
        scope.push(Entry::Val(t.clone()));
        params.push(t);
        e = body;
    }
    // V6 A18: the definition's callers must meet its own requires.
    m.assume_requires(member, None, &params, name)?;
    let (body, ret) = m.expr(&mut b, e, &mut scope)?;
    m.sort(&ret, name)?;
    m.reached.entry(member).or_default().extend(b.callees);
    m.finish(params, ret, body)
}

/// A closed expression (`cx.convert`ed), for the agreement suite: the same checks except its own
/// effects (A1: closed rows may use `/`), with no params.
///
/// The walk recurses over the body (several KiB per nesting level in debug builds), so call it
/// on a thread with a [`crate::STACK`]-sized stack (256 MiB, `alang_interp::RUN_STACK`).
#[doc(hidden)]
pub fn closed(cb: &Codebase, def: &HDef) -> Result<Program, NotAttempted> {
    let mut none = NoSpecs;
    let mut m = Mono::new(cb, &mut none)?;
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

/// V5.1 R9: the value `v` (decoded from another program's model) as a literal of `p`'s type
/// `t`, or `None` when it does not fit: a scalar of another type, or a constructor whose data
/// member, or whose declaration index, `t`'s instance does not have. Recurses over `v`, so it
/// runs on a [`crate::STACK`]-sized stack as mono does.
pub fn literal(p: &Program, t: &MTy, v: &SVal) -> Option<MExpr> {
    Some(match (t, v) {
        (MTy::Int, SVal::Int(n)) => MExpr::Int(*n),
        (MTy::Bool, SVal::Bool(b)) => MExpr::Bool(*b),
        (MTy::Char, SVal::Char(c)) => MExpr::Char(*c),
        (MTy::Unit, SVal::Unit) => MExpr::Unit,
        (MTy::Data(d), SVal::Ctor { ty, index, args }) => {
            let data = p.datas.get(*d)?;
            if data.member != *ty {
                return None;
            }
            let pos = data.ctors.iter().position(|c| c.index == *index)?;
            let fields = &data.ctors[pos].fields;
            if fields.len() != args.len() {
                return None;
            }
            let args = fields
                .iter()
                .zip(args)
                .map(|(t, a)| literal(p, t, a))
                .collect::<Option<Vec<_>>>()?;
            MExpr::Ctor(*d, pos, args)
        }
        _ => return None,
    })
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
    /// V5.1 P-1: a known function value (a specialised instance's function parameter): only
    /// ever called or passed on, never a value binder.
    Fn(FnVal),
    /// V5.1 P-1: a synthetic scope filler below a lifted lambda's captures; never looked up.
    Hole,
    /// Member `j` of the `letrec` group `group` (an index into `Mono::groups`), only ever called
    /// (LR1): a call is a call of its lifted instance. `at` is the substitution of a body inside
    /// the group's own values, where uses are monomorphic (`inst: []`); None in its body.
    Rec {
        group: usize,
        j: usize,
        at: Option<Rc<Vec<MTy>>>,
    },
    /// An outer value a lifted member's body does not capture (LR1): never used.
    Hidden,
    /// V5.1 item 2: a property's opaque input, bound to its representation `repr`: a value
    /// binder whose value in the encoding is the representation, and whose every use is the
    /// call of generate-via `fun` (at `inst`) on it, of the opaque type `ty`. A lambda or a
    /// `letrec` member that captures it is passed the representation and keeps the entry, so
    /// its uses there are that call too.
    Via {
        repr: MTy,
        ty: MTy,
        fun: MemberRef,
        inst: Vec<MTy>,
    },
}

/// One walk of a `letrec` (LR1): what lifting its members needs. A `letrec` is walked once per
/// instance of the body holding it, so its lifted instances are keyed by the walk.
#[derive(Debug)]
struct RecGroup {
    /// The enclosing definition (or property), and the `LetRec`'s node in its stored body.
    owner: MemberRef,
    node: NodeId,
    /// Each member's type parameters, type and arity (leading `Lam`s).
    tparams: Vec<Vec<u32>>,
    tys: Vec<HTy>,
    arities: Vec<usize>,
    /// Every member's type parameters, deduplicated: members may share them, and a member's
    /// value may mention one only a sibling's type has.
    union: Vec<u32>,
    /// The scope at the `LetRec`, with each outer value no member uses hidden.
    scope: Vec<Entry>,
    /// The scope positions of the captured values, outermost first: each lifted instance's
    /// leading parameters.
    caps: Vec<usize>,
    /// The enclosing body's name in reasons, and its display (the start of the lifted ones').
    who: String,
    display: String,
    /// The enclosing body is an axiom's (its sites need no obligation): its ordinal.
    axiom: Option<usize>,
    /// The enclosing body's calls are sites (V6 A12): a definition's own, or a member lifted
    /// from one; or it is a lambda in one (V5.1 P-1). So are the members' calls.
    checked: bool,
    /// V5.1 P-1 (D1): the enclosing instance's specialisation depth, which its lifted
    /// instances carry.
    depth: u32,
}

/// Whether `e` is a value binder, one the de Bruijn value indices count.
fn is_value(e: &Entry) -> bool {
    value_ty(e).is_some()
}

/// The type of the value a value binder holds in the encoding: an opaque input's (V5.1 item 2)
/// is its representation's. What a capture of it passes. None for any other entry.
fn value_ty(e: &Entry) -> Option<&MTy> {
    match e {
        Entry::Val(t) | Entry::Via { repr: t, .. } => Some(t),
        _ => None,
    }
}

/// The de Bruijn value index of the value binder at absolute scope position `pos`.
fn var_at(scope: &[Entry], pos: usize) -> MExpr {
    let k = scope[pos + 1..].iter().filter(|e| is_value(e)).count();
    MExpr::Var(k as u32)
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
    /// The node index of each node, and the source map, built on first use (a division site
    /// or a lifted lambda).
    located: Option<(HashMap<*const HCore, NodeId>, Option<SourceMap>)>,
    /// Members of other groups this body calls.
    callees: Vec<MemberRef>,
    /// An axiom's body (V6 A10), by its ordinal in [`Program::axioms`]: its division sites
    /// need no obligation, and its lambdas are its own (two callees may share a prop member,
    /// so two axioms may walk the same body).
    axiom: Option<usize>,
    /// A definition's own body (V6 A12), or a `letrec` member lifted from it or from a lambda
    /// in it (LR1): its calls of callees with requires rows are sites. Never set together
    /// with `in_lambda`: a body is a member's or a lambda's, not both.
    calls: bool,
    /// V5.1 P-1: a lambda lifted from a definition's own body, from such a lambda, or from a
    /// `letrec` member lifted from either: its calls of callees with requires rows would be no
    /// sites, so they are not attempted.
    in_lambda: bool,
    /// V5.1 P-1 with LR1: a lambda (or one nested in it) passed for a parameter whose row
    /// already has `div`, typically an assumed-total callee's own: its own `div` leaves no
    /// trace, so every `letrec` in it declines, even a structural one. So does a call of an
    /// outer `letrec` member, a call into the enclosing member's group, or such a member passed
    /// as a function argument ([`recursive_absorbed`]). The `letrec` call is conservative: it
    /// declines a call of any outer member, not only one that closes a cycle. Defence in depth
    /// since fix/assume-total-args: an argument's `div` now reaches the caller, so a cycle
    /// through such a lambda gives its member `div` and is declined before mono, unless the
    /// user claims that member total.
    div_absorbed: bool,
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
            axiom: None,
            calls: false,
            in_lambda: false,
            div_absorbed: false,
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
    /// `int->char` (V5.1 item 1): an obligation site, like a division.
    IntToChar,
    Eq,
    Compare,
}

impl Builtin {
    /// The number of arguments it takes.
    fn arity(&self) -> usize {
        match self {
            Builtin::Prim(_, n) => *n,
            Builtin::IntToChar => 1,
            Builtin::Div(_) | Builtin::Eq | Builtin::Compare => 2,
        }
    }

    /// Its parameter and result types at instance `inst` (`eq`/`compare` take one type, the
    /// rest none), or None when `inst` does not fit.
    fn signature(&self, inst: &[MTy]) -> Option<(Vec<MTy>, MTy)> {
        Some(match self {
            Builtin::Prim(Prim::Add | Prim::Sub | Prim::Mul, _) | Builtin::Div(_) => {
                (vec![MTy::Int; 2], MTy::Int)
            }
            Builtin::Prim(Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge, _) => {
                (vec![MTy::Int; 2], MTy::Bool)
            }
            Builtin::Prim(Prim::Not, _) => (vec![MTy::Bool], MTy::Bool),
            Builtin::Prim(Prim::CharToInt, _) => (vec![MTy::Char], MTy::Int),
            Builtin::IntToChar => (vec![MTy::Int], MTy::Char),
            Builtin::Eq | Builtin::Compare => {
                let [t] = inst else { return None };
                let ret = if matches!(self, Builtin::Eq) {
                    MTy::Bool
                } else {
                    MTy::Int
                };
                (vec![t.clone(); 2], ret)
            }
        })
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
        "int->char" => B::IntToChar,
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

/// A data instance's type options (L1).
#[derive(Debug, Clone)]
struct DataOpts {
    opaque: bool,
    canonical: bool,
    /// Its generate-via, relative to the type's namespace (V5.1 item 2).
    generate_via: Option<String>,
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
struct Mono<'a, 'p> {
    cb: &'a Codebase,
    /// Which callees are abstracted (V6 A6).
    specs: &'p mut dyn Specs,
    /// The property's subject: never abstracted.
    subject: Option<MemberRef>,
    /// Each callee's interface, as `specs` gave it (None: inlined), asked once per callee.
    interfaces: HashMap<MemberRef, Option<Vec<PropInfo>>>,
    /// Abstracted callees whose axioms are still to walk, first reached first.
    axioms_todo: VecDeque<(MemberRef, PropInfo)>,
    axioms: Vec<Axiom>,
    term_groups: HashMap<Hash, Rc<Vec<HDef>>>,
    data_groups: HashMap<Hash, Rc<Vec<HData>>>,
    names: HashMap<MemberRef, String>,
    datas: Vec<MData>,
    data_ix: HashMap<(Hash, u32, Vec<MTy>), DataId>,
    /// Data instances established as value sorts (A4: constructors and finite values).
    sorts: Vec<bool>,
    /// Each data instance's type options (L1).
    opts: Vec<DataOpts>,
    /// L1 A4: the first instance reachable from a data instance (itself, then its
    /// constructors' fields, transitively) that is opaque (`false`) or has canonical-via
    /// (`true`), or None.
    reach: HashMap<(DataId, bool), Option<DataId>>,
    funs: Vec<MFun>,
    /// Instances by member, type instance and (V5.1 P-1) known function arguments.
    fun_ix: HashMap<InstKey, FunId>,
    /// V5.1 P-1: a specialised instance's known function arguments by parameter position,
    /// their captures rebased to the instance's leading parameters; `fill` binds them.
    spec_fns: HashMap<FunId, Vec<(usize, FnVal)>>,
    /// Every `letrec` walk (LR1).
    groups: Vec<Rc<RecGroup>>,
    /// Lifted instances by (group walk, member, substitution), and each one's group walk.
    lifted_ix: HashMap<(usize, usize, Vec<MTy>), FunId>,
    lifted_group: HashMap<FunId, usize>,
    /// V5.1 P-1: each lifted lambda by its enclosing instance (None: a property, axiom or
    /// closed body), the axiom whose walk lifted it (its ordinal; None outside axioms), and
    /// its `Lam` node. The nodes live in `term_groups` (or the closed expression) for the
    /// whole walk, so the pointers are stable. Two callees whose specs share a prop member
    /// walk the same nodes, each with its own `self`, so the axiom is part of the key.
    lambda_ix: HashMap<LambdaKey, FunId>,
    /// V5.1 P-1: the lambdas lifted from each enclosing body (as `lambda_ix` keys it), in
    /// order: a later lambda whose lifted code is identical reuses one of them
    /// (`share_lambda`). The `lifted_*` maps above are `letrec` members' (LR1).
    lambdas: HashMap<(Option<FunId>, Option<usize>), Vec<FunId>>,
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
    /// A definition's program (V6 A12): abstract nothing, and assume callees' requires (A19).
    inline_only: bool,
    /// Each callee's requires rows, as `specs` gave them, asked once per callee.
    requires: HashMap<MemberRef, Vec<(String, MemberRef)>>,
    calls: Vec<CallSite>,
    assumes: Vec<(Option<FunId>, FunId)>,
    /// V5.1 item 3: a property program, whose calls of instances with requires rows are call
    /// sites, and whose instances with obligation sites assume their rows.
    own_requires: bool,
    /// V5.1 item 3: the instances whose calls are checked against their requires rows (those
    /// that assume them, and abstracted callees), and those rows' instances at the instance's
    /// parameters.
    own_rows: HashMap<FunId, Vec<(String, FunId)>>,
    /// V5.1 item 3: the rows assumed so far, as [`Program::assumed_rows`].
    assumed_rows: Vec<(String, MemberRef, MemberRef)>,
    /// V5.1 item 3: the instances `assume_own_rows` has decided.
    rows_done: HashSet<FunId>,
    /// V5.1 item 3: whether each requires row member is in the fragment on its own.
    rows_ok: HashMap<MemberRef, bool>,
    /// The property's requires guard (V5.1 R8), set by `prop_body` (never for an axiom).
    guard: Option<MExpr>,
    /// The property's inputs' vias (V5.1 item 2), as [`Program::vias`], set by `prop_body`
    /// (never for an axiom).
    vias: Vec<Option<Via>>,
}

impl<'a, 'p> Mono<'a, 'p> {
    fn new(cb: &'a Codebase, specs: &'p mut dyn Specs) -> R<Self> {
        let active = cb
            .assumptions()
            .map_err(internal)?
            .into_iter()
            .filter(|a| !a.stale)
            .map(|a| (a.at, a.name))
            .collect();
        Ok(Mono {
            cb,
            specs,
            subject: None,
            interfaces: HashMap::new(),
            axioms_todo: VecDeque::new(),
            axioms: Vec::new(),
            term_groups: HashMap::new(),
            data_groups: HashMap::new(),
            names: HashMap::new(),
            datas: Vec::new(),
            data_ix: HashMap::new(),
            sorts: Vec::new(),
            opts: Vec::new(),
            reach: HashMap::new(),
            funs: Vec::new(),
            fun_ix: HashMap::new(),
            groups: Vec::new(),
            lifted_ix: HashMap::new(),
            lifted_group: HashMap::new(),
            spec_fns: HashMap::new(),
            lambda_ix: HashMap::new(),
            lambdas: HashMap::new(),
            fresh: Vec::new(),
            active,
            assumed: Vec::new(),
            sites: Vec::new(),
            div_pending: Vec::new(),
            effects_done: HashSet::new(),
            reached: HashMap::new(),
            inline_only: false,
            requires: HashMap::new(),
            calls: Vec::new(),
            assumes: Vec::new(),
            own_requires: false,
            own_rows: HashMap::new(),
            assumed_rows: Vec::new(),
            rows_done: HashSet::new(),
            rows_ok: HashMap::new(),
            guard: None,
            vias: Vec::new(),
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
                // A1: only `/`, `%` and `int->char` (V5.1 item 1), which get definedness
                // obligations.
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

    /// The property `prop`'s inputs and Bool body (A2–A6), `name` naming it in reasons;
    /// `implementation` is bound to its `self` (A6). An `axiom`'s body (V6 A10) is walked the
    /// same way, with the abstracted callee as its `self`. `axiom` is its ordinal in
    /// [`Program::axioms`].
    fn prop_body(
        &mut self,
        prop: MemberRef,
        name: &str,
        implementation: Option<MemberRef>,
        axiom: Option<usize>,
    ) -> R<(Vec<MTy>, MExpr)> {
        let (defs, i) = self.def(prop)?;
        let def = &defs[i];
        self.effects(prop, def, name)?;
        let mut b = Body::new(
            Some(prop),
            None,
            name,
            ints(def.scheme.first_order.len()),
            &def.body,
        );
        b.axiom = axiom;
        // V8: a conformance property, its handler eliminated (`handlers.rs`). The rewritten
        // body's nodes carry no source location: a failure in it falls back to the property's
        // name.
        let rewritten = match implementation {
            None if axiom.is_none() => self.without_handler(&def.body)?,
            _ => None,
        };
        let mut scope = Vec::new();
        let mut e = rewritten.as_ref().unwrap_or(&def.body);
        if let Some(imp) = implementation {
            let HCore::Lam { body, .. } = e else {
                return Err(cannot_follow(name));
            };
            let idefs = self.terms(imp.hash)?;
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
                    let t = self.ty(param_ty, &b.subst, None, name)?;
                    // V5.1 item 2: a top-level opaque input is quantified over its
                    // generate-via's input. An axiom's inputs stay as they were: one over an
                    // opaque type declines (V6 A7).
                    let via = if axiom.is_some() {
                        None
                    } else {
                        self.via_input(&t, name)?
                    };
                    let (p, entry, via) = match via {
                        Some((repr, entry, via)) => (repr, entry, Some(via)),
                        None => (t.clone(), Entry::Val(t), None),
                    };
                    self.transparent(&p)?;
                    self.sort(&p, name)?;
                    scope.push(entry);
                    params.push(p);
                    if axiom.is_none() {
                        self.vias.push(via);
                    }
                    e = body;
                }
                // The spec wrapper binds the subject again before the inputs (`with_self`).
                HCore::Let {
                    tparams,
                    value,
                    body,
                } if tparams.is_empty() => match self.alias(&scope, value) {
                    Some(alias) => {
                        scope.push(alias);
                        e = body;
                    }
                    None => break,
                },
                _ => break,
            }
        }
        // V5.1 R8: a guarded property's body is `(if C BODY true)` (V6 A3), `C` calls of its
        // requires rows. An axiom's guard is its own proof's business, never this program's.
        let guarded = axiom.is_none()
            && match e {
                HCore::If(c, _, t) if matches!(**t, HCore::Lit(Lit::Bool(true))) => {
                    // A failed lookup declines the program: taken as `false`, it would skip
                    // R8's check.
                    let cb = self.cb;
                    let failed = std::cell::Cell::new(None);
                    let is = alang_store::is_guard_condition(c, &|h| {
                        cb.is_requires_group(h).unwrap_or_else(|d| {
                            failed.set(Some(d));
                            false
                        })
                    });
                    if let Some(d) = failed.take() {
                        return Err(internal(d));
                    }
                    is
                }
                _ => false,
            };
        let (body, ret) = self.expr(&mut b, e, &mut scope)?;
        if ret != MTy::Bool {
            return Err(cannot_follow(name));
        }
        if guarded && let MExpr::If(c, _, _) = &body {
            self.guard = Some((**c).clone());
        }
        self.reached.entry(prop).or_default().extend(b.callees);
        Ok((params, body))
    }

    /// A property `(fn (x…) (H (fn () BODY)))` whose `H` holds a handler (V8 §3): the property
    /// with the handler eliminated, or `uses a handler in H` outside `handlers.rs`'s fragment.
    /// `None` for any other property.
    fn without_handler(&mut self, body: &HCore) -> R<Option<HCore>> {
        let mut e = body;
        while let HCore::Lam { body, .. } = e {
            e = body;
        }
        let HCore::App(f, thunk) = e else {
            return Ok(None);
        };
        let (
            HCore::Ref {
                target: TermRef::Def { group, index },
                ..
            },
            HCore::Lam { .. },
        ) = (&**f, &**thunk)
        else {
            return Ok(None);
        };
        let h = MemberRef {
            hash: *group,
            idx: *index,
        };
        let (g, i) = self.def(h)?;
        if !g[i]
            .body
            .preorder()
            .iter()
            .any(|n| matches!(n, HCore::Handle { .. }))
        {
            return Ok(None);
        }
        let cb = self.cb;
        // Definitions load through the term-group cache, lent to `load` for the elimination.
        let groups = RefCell::new(std::mem::take(&mut self.term_groups));
        let load = |h: Hash, i: u32| {
            let mut groups = groups.borrow_mut();
            let g = match groups.entry(h) {
                hash_map::Entry::Occupied(g) => g.into_mut(),
                hash_map::Entry::Vacant(g) => g.insert(Rc::new(cb.term_group(&h).ok()?)),
            };
            g.get(i as usize).cloned()
        };
        let arities = |h: Hash| {
            let (_, ops) = cb.effect_ops(&h).ok()?;
            Some(ops.into_iter().map(|(_, n)| n).collect())
        };
        let out = crate::handlers::eliminate(body, load, arities);
        self.term_groups = groups.into_inner();
        match out {
            Some(e) => Ok(Some(e)),
            None => Err(no(format!("uses a handler in {}", self.term_name(h)?))),
        }
    }

    /// Fills the function instances still to do (depth first, in first-reference order) and
    /// walks the axioms still to do (V6 A10), alternately until neither has any left (an axiom
    /// may reach new functions, and they new axioms), then settles `div` and assembles the
    /// program.
    ///
    /// An axiom mono declines (a construct outside the fragment, a type it cannot follow, a
    /// cap) declines the whole program, which for a modular program means the attempt falls
    /// back to inlining (V6 A7). That is sound: the inlined attempt rests on no axiom.
    fn finish(mut self, params: Vec<MTy>, ret: MTy, body: MExpr) -> R<Program> {
        // V5.1 item 3: assuming an instance's rows registers their instances, which may reach
        // new functions (and sites), so repeat until no new instance is assumed.
        loop {
            loop {
                let mut stack: Vec<FunId> = self.fresh.drain(..).rev().collect();
                while let Some(f) = stack.pop() {
                    self.fill(f)?;
                    stack.extend(self.fresh.drain(..).rev());
                }
                let Some((callee, q)) = self.axioms_todo.pop_front() else {
                    break;
                };
                let (aparams, abody) =
                    self.prop_body(q.member, &q.name, Some(callee), Some(self.axioms.len()))?;
                self.axioms.push(Axiom {
                    callee,
                    prop: q.member,
                    name: q.name,
                    params: aparams,
                    body: abody,
                });
            }
            if !self.assume_own_rows()? {
                break;
            }
        }
        let obligation_calls = self.obligation_calls()?;
        let mut assumed_rows = std::mem::take(&mut self.assumed_rows);
        assumed_rows.sort();
        assumed_rows.dedup();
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
        let mut abstracted = Vec::new();
        for f in 0..self.funs.len() {
            if self.funs[f].opaque {
                let m = self.funs[f].member;
                abstracted.push((self.term_name(m)?, m));
            }
        }
        abstracted.sort();
        abstracted.dedup();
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
            axioms: self.axioms,
            abstracted,
            calls: self.calls,
            assumes: self.assumes,
            obligation_calls,
            assumed_rows,
            guard: self.guard,
            vias: self.vias,
        })
    }

    /// V5.1 item 3 (D3): in a property program, decides each instance not yet decided that
    /// has obligation sites outside axioms and is neither opaque, a lifted lambda nor a
    /// specialised copy (whose parameters are not its member's): when it has requires rows,
    /// each in the fragment ([`Self::row_in_fragment`]), they are assumed in its body and its
    /// calls checked against them. A row outside the fragment leaves its obligations posed
    /// unassumed, as before item 3. Each abstracted callee has its calls checked too against
    /// each of its rows in the fragment (its proved props may rest on them), with nothing to
    /// assume.
    /// Returns whether it registered any rows.
    fn assume_own_rows(&mut self) -> R<bool> {
        if !self.own_requires {
            return Ok(false);
        }
        let mut todo: Vec<FunId> = self
            .sites
            .iter()
            .filter(|s| !s.in_axiom)
            .filter_map(|s| s.fun)
            .filter(|f| {
                let fun = &self.funs[*f];
                // A lifted `letrec` member's parameters are not its member's either (LR1).
                !fun.opaque && !fun.lambda && fun.lifted.is_none() && fun.fns.is_empty()
            })
            .chain((0..self.funs.len()).filter(|f| self.funs[*f].opaque))
            .filter(|f| !self.rows_done.contains(f))
            .collect();
        todo.sort_unstable();
        todo.dedup();
        let mut any = false;
        for f in todo {
            self.rows_done.insert(f);
            let m = self.funs[f].member;
            let rows = self.rows_of(m);
            if rows.is_empty() {
                continue;
            }
            let opaque = self.funs[f].opaque;
            // The rows in the fragment. An instance that assumes rows assumes all or none:
            // one outside the fragment leaves its obligations unassumed. An abstracted
            // callee's calls are checked against each row in the fragment: no proof assumes
            // one outside it, and a changed row is another member, which invalidates the proofs
            // that assumed the old one.
            let mut kept = Vec::with_capacity(rows.len());
            for (row, rm) in rows {
                if self.row_in_fragment(rm)? {
                    kept.push((row, rm));
                }
            }
            if kept.is_empty() || (!opaque && kept.len() != self.rows_of(m).len()) {
                continue;
            }
            let who = self.term_name(m)?;
            let params = self.funs[f].params.clone();
            let mut own = Vec::with_capacity(kept.len());
            for (row, rm) in kept {
                // Load-bearing for an abstracted callee: the rows its calls are checked
                // against are no tagged entries of the proof (`Program::assumed_rows`). They
                // are covered because these row instances are filled functions in the
                // encoding's declarations, so they are hashed into the caller's modular key:
                // a row change changes the key.
                let rf = self.row_instance(rm, &params, &who)?;
                if !opaque {
                    self.assumes.push((Some(f), rf));
                    self.assumed_rows.push((format!("{who}/{row}"), m, rm));
                }
                own.push((row, rf));
            }
            self.own_rows.insert(f, own);
            any = true;
        }
        Ok(any)
    }

    /// V5.1 item 3: whether requires row `rm` is in the fragment on its own, as a definition
    /// with nothing assumed (decided once per row). A throwaway walk: one outside it would
    /// otherwise decline the whole program once its instance is registered.
    fn row_in_fragment(&mut self, rm: MemberRef) -> R<bool> {
        if let Some(&ok) = self.rows_ok.get(&rm) {
            return Ok(ok);
        }
        let name = self.term_name(rm)?;
        let ok = definition(self.cb, rm, &name, &mut NoSpecs).is_ok();
        self.rows_ok.insert(rm, ok);
        Ok(ok)
    }

    /// V5.1 item 3 (D3): the call sites of the instances whose calls are checked, their rows
    /// filled in. A call of an instance whose rows are assumed inside an axiom's body declines
    /// the program: its body has no obligations of its own (V6 A10), and a call obligation
    /// there is not built (conservative, and rare). An abstracted callee's call in an axiom
    /// needs none: an axiom is never run, and the callee has no body here whose obligations
    /// assume its rows (the axiom's own proof checked that call).
    fn obligation_calls(&mut self) -> R<Vec<CallSiteId>> {
        let mut out = Vec::new();
        for (s, call) in self.calls.iter_mut().enumerate() {
            let Some(rows) = self.own_rows.get(&call.target) else {
                continue;
            };
            if call.in_axiom && self.funs[call.target].opaque {
                continue;
            }
            if call.in_axiom {
                let row = rows.first().map_or("", |(r, _)| r.as_str());
                return Err(no(format!(
                    "a call may break {}/{row} at {} (in an axiom)",
                    call.callee, call.path
                )));
            }
            call.requires = rows.clone();
            out.push(s);
        }
        Ok(out)
    }

    /// Walks function instance `f`'s body.
    fn fill(&mut self, f: FunId) -> R<()> {
        if self.funs[f].lifted.is_some() {
            return self.fill_lifted(f);
        }
        let m = self.funs[f].member;
        let who = self.term_name(m)?;
        let (g, i) = self.def(m)?;
        let def = &g[i];
        self.effects(m, def, &who)?;
        let mut b = Body::new(Some(m), Some(f), &who, self.funs[f].inst.clone(), &def.body);
        let mut scope = Vec::new();
        // V5.1 P-1: a specialised instance takes its arguments' captured values first, and
        // binds each function parameter to its known function.
        let fns = self.spec_fns.get(&f).cloned().unwrap_or_default();
        // A copy's parameters are not its member's, so its rows (A19) cannot be applied to
        // them. `call` refuses such a copy first; this keeps one from ever being posed.
        if !fns.is_empty() && self.inline_only && !self.rows_of(m).is_empty() {
            debug_assert!(
                false,
                "a copy of {who}, which has requires rows, was registered"
            );
            return Err(no(format!("internal: a copy of {who} has requires rows")));
        }
        let ncaps: usize = fns.iter().map(|(_, fv)| fv.captures.len()).sum();
        for t in &self.funs[f].params[..ncaps] {
            scope.push(Entry::Val(t.clone()));
        }
        // `pos` counts the definition's parameters, `next` the copy's own (after the
        // captures): a function parameter has no copy parameter.
        let (mut pos, mut next) = (0, ncaps);
        let mut e = &def.body;
        while let HCore::Lam { param_ty, body } = e {
            if let Some((_, fv)) = fns.iter().find(|(p, _)| *p == pos) {
                scope.push(Entry::Fn(fv.clone()));
            } else {
                let t = self.ty(param_ty, &b.subst, None, &who)?;
                if self.funs[f].params.get(next) != Some(&t) {
                    return Err(cannot_follow(&who));
                }
                scope.push(Entry::Val(t));
                next += 1;
            }
            pos += 1;
            e = body;
        }
        let (body, t) = self.expr(&mut b, e, &mut scope)?;
        if t != self.funs[f].ret {
            return Err(cannot_follow(&who));
        }
        self.funs[f].body = body;
        self.reached.entry(m).or_default().extend(b.callees);
        // V6 A19: in a definition's program, a callee's divisions are posed under its requires.
        if self.inline_only {
            let params = self.funs[f].params.clone();
            self.assume_requires(m, Some(f), &params, &who)?;
        }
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
        self.opts.push(DataOpts {
            opaque: hd.options.opaque,
            canonical: hd.options.canonical_via.is_some(),
            generate_via: hd.options.generate_via.clone(),
        });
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

    /// L1 A4: the first data instance reachable from `t` (itself, then its constructors'
    /// fields, breadth first) that is opaque (`canonical` false) or has canonical-via
    /// (`canonical` true), cached per instance.
    fn reaches(&mut self, t: &MTy, canonical: bool) -> Option<DataId> {
        let MTy::Data(root) = t else { return None };
        if let Some(r) = self.reach.get(&(*root, canonical)) {
            return *r;
        }
        let flag = |m: &Self, d: DataId| {
            let o = &m.opts[d];
            if canonical { o.canonical } else { o.opaque }
        };
        let mut seen = vec![*root];
        let mut i = 0;
        let mut found = None;
        while i < seen.len() {
            let d = seen[i];
            i += 1;
            if flag(self, d) {
                found = Some(d);
                break;
            }
            if let Some(r) = self.reach.get(&(d, canonical)) {
                if r.is_some() {
                    found = *r;
                    break;
                }
                continue;
            }
            for c in &self.datas[d].ctors {
                for f in &c.fields {
                    if let MTy::Data(x) = f
                        && !seen.contains(x)
                    {
                        seen.push(*x);
                    }
                }
            }
        }
        self.reach.insert((*root, canonical), found);
        found
    }

    /// L1 A4: an input that holds an opaque type is not attempted.
    fn transparent(&mut self, t: &MTy) -> R<()> {
        match self.reaches(t, false) {
            Some(d) => Err(no(format!("uses opaque type {}", self.datas[d].display))),
            None => Ok(()),
        }
    }

    /// V5.1 item 2: when property input type `t` is an opaque type with a generate-via `f`,
    /// the input's representation type (`f`'s parameter, with `f`'s type variables bound by
    /// matching its result against `t`), its scope entry ([`Entry::Via`]) and its [`Via`].
    /// `f`'s other type variables are `Int`, as the harness generates them. `f` must be a
    /// one-argument definition; it is walked at the input's first use, so one outside the
    /// fragment declines the property with its own reason. None for any other type (an opaque
    /// type inside another one included: `transparent` names it). `name` names the property
    /// in reasons.
    fn via_input(&mut self, t: &MTy, name: &str) -> R<Option<(MTy, Entry, Via)>> {
        let MTy::Data(d) = t else { return Ok(None) };
        let (true, Some(rel)) = (self.opts[*d].opaque, self.opts[*d].generate_via.clone()) else {
            return Ok(None);
        };
        let (h, i) = self.datas[*d].member;
        let ty_name = self.cb.data_name(&h, i).map_err(internal)?;
        let full = alang_syntax::qualify(alang_syntax::namespace_of(&ty_name), &rel);
        let data = MemberRef { hash: h, idx: i };
        let Some(fun) = self
            .cb
            .via_member_for(&full, data, alang_store::ViaRole::Generate)
            .map_err(internal)?
        else {
            return Err(no(format!(
                "uses opaque type {} (its generate-via {full} is not defined)",
                self.datas[*d].display
            )));
        };
        let (g, k) = self.def(fun)?;
        let def = &g[k];
        let HTy::Fun(param, _, res) = &def.scheme.ty else {
            return Err(cannot_follow(name));
        };
        if arity(&def.body) != 1 {
            return Err(no(format!(
                "uses opaque type {} (its generate-via {full} is not a one-argument fn)",
                self.datas[*d].display
            )));
        }
        let mut binds = vec![None; def.scheme.first_order.len()];
        if !self.unify(res, t, &mut binds, None, name)? {
            return Err(cannot_follow(name));
        }
        let inst: Vec<MTy> = binds.into_iter().map(|b| b.unwrap_or(MTy::Int)).collect();
        let who = self.term_name(fun)?;
        let repr = self.ty(param, &inst, None, &who)?;
        let entry = Entry::Via {
            repr: repr.clone(),
            ty: t.clone(),
            fun,
            inst,
        };
        Ok(Some((repr, entry, Via { data: (h, i) })))
    }

    /// V5.1 item 2: a use of the opaque input at `index` (an [`Entry::Via`]), at node `node` of
    /// body `b`: its generate-via applied to its representation, walked as a call (A3) of the
    /// representation's variable. So it is a call like any other: a generate-via with requires
    /// rows gets a call site, checked against them (V5.1 item 3, D3), and one with an
    /// interface may be abstracted (V6 A6).
    fn via_use(
        &mut self,
        b: &mut Body,
        node: &HCore,
        index: u32,
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let pos = scope.len() - 1 - index as usize;
        let Entry::Via {
            repr,
            ty,
            fun,
            inst,
        } = scope[pos].clone()
        else {
            return Err(cannot_follow(&b.who));
        };
        // The call's argument is the same variable. For the walk its entry is swapped to the
        // representation's `Val`, so walking the argument gives the representation's variable
        // rather than coming back here; it is restored afterwards, whatever the outcome. The
        // argument node is synthetic, not in the body's tree, so nothing may locate it: the call
        // site (and its path) is `node`'s, the use itself.
        let saved = std::mem::replace(&mut scope[pos], Entry::Val(repr));
        let arg = HCore::Var {
            index,
            inst: Vec::new(),
        };
        let r = self.call(b, node, fun, Inst::Mono(inst), &[&arg], scope);
        scope[pos] = saved;
        let (e, t) = r?;
        if t != ty {
            return Err(cannot_follow(&b.who));
        }
        Ok((e, t))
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
        let vals = scope[pos + 1..].iter().filter(|e| is_value(e)).count();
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

    /// A literal and its type; String, Float and Bytes literals are outside the fragment.
    fn lit(&self, l: &Lit, who: &str) -> R<(MExpr, MTy)> {
        Ok(match l {
            Lit::Int(n) => (MExpr::Int(*n), MTy::Int),
            Lit::Bool(b) => (MExpr::Bool(*b), MTy::Bool),
            Lit::Char(c) => (MExpr::Char(*c), MTy::Char),
            Lit::Unit => (MExpr::Unit, MTy::Unit),
            Lit::Str(_) => return Err(no(format!("uses String in {who}"))),
            Lit::Float(_) => return Err(no(format!("uses Float in {who}"))),
            Lit::Bytes(_) => return Err(no(format!("uses Bytes in {who}"))),
        })
    }

    /// Converts `e`, returning the expression and its synthesised type (A5).
    fn expr(&mut self, b: &mut Body, e: &HCore, scope: &mut Vec<Entry>) -> R<(MExpr, MTy)> {
        match e {
            HCore::Lit(l) => self.lit(l, &b.who),
            HCore::Var { index, .. } => match self.lookup(scope, *index, &b.who)? {
                (Entry::Val(t), k) => Ok((MExpr::Var(k), t.clone())),
                (Entry::Via { .. }, _) => self.via_use(b, e, *index, scope),
                // V5.1 P-1: a known function is only called or passed on, never a value.
                (Entry::Alias(..) | Entry::Fn(_) | Entry::Rec { .. }, _) => Err(fn_value(&b.who)),
                (Entry::Hole | Entry::Hidden, _) => Err(cannot_follow(&b.who)),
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
            HCore::LetRec { binds, body } => self.letrec(b, e, binds, body, scope),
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
            HCore::Hole { .. } => Err(no(format!("has a hole in {}", b.who))),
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
                self.structural(b, name, inst)?;
                let Some(op) = builtin(name) else {
                    return Err(no(format!("uses `{name}` in {}", b.who)));
                };
                if args.len() != op.arity() {
                    return Err(fn_value(&b.who));
                }
                let (es, ts) = self.args(b, args, scope)?;
                let minst = self.tys(inst, &b.subst, &b.who)?;
                self.builtin_call(b, node, op, &minst, es, ts)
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
                self.call(b, node, m, Inst::Stored(inst), args, scope)
            }
            HCore::Var { index, inst: vinst } => match self.lookup(scope, *index, &b.who)? {
                (Entry::Alias(m, inst), _) => {
                    let (m, inst) = (*m, inst.clone());
                    self.call(b, node, m, Inst::Mono(inst), args, scope)
                }
                (Entry::Rec { group, j, at }, _) => {
                    let (group, j, at) = (*group, *j, at.clone());
                    self.call_local(b, group, j, at, vinst, args, scope)
                }
                (Entry::Fn(fv), _) => {
                    let fv = fv.clone();
                    self.call_fn(b, node, &fv, args, scope)
                }
                (Entry::Val(_) | Entry::Via { .. }, _) => Err(fn_value(&b.who)),
                (Entry::Hole | Entry::Hidden, _) => Err(cannot_follow(&b.who)),
            },
            // Performing an operation, or applying a handler's result.
            HCore::Op { .. } | HCore::Handle { .. } => self.expr(b, head, scope),
            // Applying anything else (a lambda, say) applies a function value.
            _ => Err(fn_value(&b.who)),
        }
    }

    /// Whitelisted builtin `op` (A3) at instance `inst`, applied to the converted arguments
    /// `es` of types `ts` (exactly its arity); `node` is the call, where an obligation site goes.
    fn builtin_call(
        &mut self,
        b: &mut Body,
        node: &HCore,
        op: Builtin,
        inst: &[MTy],
        es: Vec<MExpr>,
        ts: Vec<MTy>,
    ) -> R<(MExpr, MTy)> {
        let (want, ret) = op.signature(inst).ok_or_else(|| cannot_follow(&b.who))?;
        if ts != want {
            return Err(cannot_follow(&b.who));
        }
        let e = match op {
            Builtin::Prim(p, _) => MExpr::Prim(p, es),
            Builtin::Div(d) => {
                let site = self.site(b, node, SiteKind::Div);
                let [x, y]: [MExpr; 2] = es.try_into().expect("two arguments");
                MExpr::Div(d, site, Box::new(x), Box::new(y))
            }
            Builtin::IntToChar => {
                let site = self.site(b, node, SiteKind::IntToChar);
                let [x]: [MExpr; 1] = es.try_into().expect("one argument");
                MExpr::IntToChar(site, Box::new(x))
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

    /// L1 A4: `eq`, `compare`, `hash` and `show` at a type that reaches canonical-via are
    /// refused: their encoding is structural, a canonical type's meaning is not. An instance
    /// outside the fragment is left to whoever converts it.
    fn structural(&mut self, b: &Body, name: &str, inst: &[HTy]) -> R<()> {
        if let ("eq" | "compare" | "hash" | "show", [t]) = (name, inst)
            && let Ok(t) = self.ty(t, &b.subst, None, &b.who)
            && let Some(d) = self.reaches(&t, true)
        {
            return Err(no(format!(
                "uses {name} on {}, which has canonical-via, in {}",
                self.datas[d].display, b.who
            )));
        }
        Ok(())
    }

    /// Each of `hs` in fragment types under `subst`.
    fn tys(&mut self, hs: &[HTy], subst: &[MTy], who: &str) -> R<Vec<MTy>> {
        let mut out = Vec::with_capacity(hs.len());
        for h in hs {
            out.push(self.ty(h, subst, None, who)?);
        }
        Ok(out)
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

    /// A call of member `m` (A3: exactly its arity) at the instance `inst` gives. `m` is
    /// resolved first, then the arguments are walked left to right, all of them before an
    /// arity mismatch is reported, so an offending argument is the first offender, not the
    /// call.
    ///
    /// V5.1 P-1: an argument for a function-typed parameter must be a known function
    /// ([`Self::known_fn`]); the call is then to `m`'s copy specialised for those arguments,
    /// passed their captured values and the other arguments.
    fn call(
        &mut self,
        b: &mut Body,
        node: &HCore,
        m: MemberRef,
        inst: Inst,
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let (g, i) = self.def(m)?;
        let def = &g[i];
        if arity(&def.body) != args.len() {
            self.args(b, args, scope)?;
            return Err(fn_value(&b.who));
        }
        // The parameter types, in `m`'s own variables.
        let mut ptys = Vec::with_capacity(args.len());
        let mut t = &def.scheme.ty;
        while let HTy::Fun(p, _, r) = t
            && ptys.len() < args.len()
        {
            ptys.push(&**p);
            t = r;
        }
        let mut fns: Vec<(usize, FnVal)> = Vec::new();
        let mut es = Vec::with_capacity(args.len());
        let mut ts = Vec::with_capacity(args.len());
        for (k, a) in args.iter().enumerate() {
            match ptys.get(k) {
                Some(want @ HTy::Fun(..)) => match self.known_fn(b, a, want, scope)? {
                    Some(fv) => fns.push((k, fv)),
                    None => {
                        return Err(no(format!(
                            "uses a function value in {} (argument {} of {} is not a known \
                             function)",
                            b.who,
                            k + 1,
                            self.term_name(m)?
                        )));
                    }
                },
                _ => {
                    let (e, t) = self.expr(b, a, scope)?;
                    es.push(e);
                    ts.push(t);
                }
            }
        }
        // V5.1 P-1: a call of the enclosing member's own group from a div-absorbed body may
        // close a cycle whose `div` the callee's row absorbed.
        if b.div_absorbed && Some(m.hash) == b.group() {
            return Err(recursive_absorbed(&b.who));
        }
        let vars = def.scheme.first_order.len();
        let inst = match inst {
            Inst::Mono(v) => v,
            Inst::Stored(hs) if hs.len() == vars => self.tys(hs, &b.subst, &b.who)?,
            // A monomorphic use inside its own recursive group: the arguments fix the instance,
            // a known function's signature included (V5.1 P-1).
            Inst::Stored([]) => {
                let mut binds = vec![None; vars];
                let mut vals = ts.iter();
                for (k, p) in ptys.iter().enumerate() {
                    let ok = match fns.iter().find(|(j, _)| *j == k) {
                        Some((_, fv)) => self.unify_fn(p, fv, &mut binds, &b.who)?,
                        None => match vals.next() {
                            Some(a) => self.unify(p, a, &mut binds, None, &b.who)?,
                            None => false,
                        },
                    };
                    if !ok {
                        return Err(cannot_follow(&b.who));
                    }
                }
                binds
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| cannot_follow(&b.who))?
            }
            Inst::Stored(_) => return Err(cannot_follow(&b.who)),
        };
        let (f, caps) = if fns.is_empty() {
            let opaque = self.abstracts(b, m, g.len(), &inst)?;
            (self.instance(m, def, inst, opaque)?, Vec::new())
        } else {
            // V5.1 P-1: each known function must have the type its parameter has here.
            // A lifted lambda's result is the type its body synthesised: checked here.
            for (k, fv) in &fns {
                let (ps, r) = self.fn_sig(ptys[*k], fv.params.len(), &inst, &b.who)?;
                if ps != fv.params || r != fv.ret {
                    return Err(cannot_follow(&b.who));
                }
            }
            // A copy's parameters are not `m`'s, so neither a call site (A12) nor A19 can pose
            // `m`'s rows over them, and nothing checks the copy's calls of the argument.
            self.unchecked_rows(m, |c| {
                format!(
                    "passes a function argument to {c}, which has requires rows, in {}",
                    b.who
                )
            })?;
            let mut caps = Vec::new();
            let mut cap_tys = Vec::new();
            for &p in fns.iter().flat_map(|(_, fv)| &fv.captures) {
                // An opaque input (V5.1 item 2) is passed as its representation.
                let Some(t) = scope.get(p).and_then(value_ty) else {
                    return Err(cannot_follow(&b.who));
                };
                cap_tys.push(t.clone());
                caps.push(var_at(scope, p));
            }
            (self.specialised(m, def, inst, fns, cap_tys, &b.who)?, caps)
        };
        let params = &self.funs[f].params;
        if params.len() != caps.len() + ts.len() || params[caps.len()..] != ts[..] {
            return Err(cannot_follow(&b.who));
        }
        if Some(m.hash) != b.group() {
            b.callees.push(m);
        }
        // V5.1 P-1: a lambda's calls are no call sites (A12), so nothing would check the rows.
        if b.in_lambda {
            self.unchecked_rows(m, |c| {
                format!(
                    "calls {c}, which has requires rows, inside a function argument in {}",
                    b.who
                )
            })?;
        }
        let ret = self.funs[f].ret.clone();
        let call = MExpr::Call(f, caps.into_iter().chain(es).collect());
        if b.calls
            && let Some(site) = self.call_site(b, node, m, f, &ts)?
        {
            return Ok((MExpr::Site(site, Box::new(call)), ret));
        }
        // V5.1 item 3: every call of an instance that may assume its rows, or of an abstracted
        // callee, is a call site; `finish` decides which are checked. A copy's never is.
        if self.own_requires && self.funs[f].fns.is_empty() && !self.rows_of(m).is_empty() {
            let site = self.obligation_call(b, node, m, f, &ts)?;
            return Ok((MExpr::Site(site, Box::new(call)), ret));
        }
        Ok((call, ret))
    }

    /// Whether a call of `m` (whose group has `group_len` members) at `inst`, from body `b`,
    /// is abstracted (V6 A6): `m` is not the subject, the call is not inside `m`'s own group,
    /// `m`'s group has one member and is not a requires row's, the instance is all-`Int`,
    /// and `specs` gives `m` an interface. The first time, `m`'s axioms are queued.
    /// Each queued axiom must later pass mono too (see `finish`): one it declines declines the
    /// whole program, and the attempt falls back to inlining.
    fn abstracts(&mut self, b: &Body, m: MemberRef, group_len: usize, inst: &[MTy]) -> R<bool> {
        if self.inline_only
            || Some(m) == self.subject
            || Some(m.hash) == b.group()
            || group_len != 1
            || inst.iter().any(|t| *t != MTy::Int)
        {
            return Ok(false);
        }
        if let Some(props) = self.interfaces.get(&m) {
            return Ok(props.is_some());
        }
        // A requires row (V6 A1) is always inlined: never asked about, whatever its name.
        let props = if self.cb.is_requires_group(&m.hash).map_err(internal)? {
            None
        } else {
            self.specs.interface(m).filter(|ps| !ps.is_empty())
        };
        if let Some(ps) = &props {
            self.axioms_todo.extend(ps.iter().map(|q| (m, q.clone())));
        }
        let abstracted = props.is_some();
        self.interfaces.insert(m, props);
        Ok(abstracted)
    }

    /// Function instance `(m, inst)`, registered (with its signature) on first sight; an
    /// `opaque` one (V6 A10) has no body to fill. One instance is never both.
    fn instance(&mut self, m: MemberRef, def: &HDef, inst: Vec<MTy>, opaque: bool) -> R<FunId> {
        if let Some(f) = self.fun_ix.get(&(m, inst.clone(), Vec::new())) {
            if self.funs[*f].opaque != opaque {
                return Err(cannot_follow(&self.funs[*f].display));
            }
            return Ok(*f);
        }
        let name = self.term_name(m)?;
        let (params, ret) = self.signature(m, def, &inst)?;
        let display = self.with_args(&name, &inst);
        self.register((m, inst, Vec::new()), display, params, ret, opaque, 0)
    }

    /// Registers function instance `key` with its display and signature (body to fill unless
    /// `opaque`), within [`MAX_FUNS`].
    fn register(
        &mut self,
        key: InstKey,
        display: String,
        params: Vec<MTy>,
        ret: MTy,
        opaque: bool,
        depth: u32,
    ) -> R<FunId> {
        if self.funs.len() >= MAX_FUNS {
            return Err(no("needs too many instances"));
        }
        let f = self.funs.len();
        let (member, inst, fns) = key.clone();
        self.funs.push(MFun {
            member,
            inst,
            display,
            params,
            ret,
            body: MExpr::Unit,
            opaque,
            fns,
            lambda: false,
            depth,
            lifted: None,
        });
        self.fun_ix.insert(key, f);
        if !opaque {
            self.fresh.push(f);
        }
        Ok(f)
    }

    /// A `letrec` (LR1) at `node` of body `b`: its members become scope entries for its body,
    /// a saturated call of one is a call of its lifted instance ([`Self::lifted`], filled later
    /// like any function instance), and the value is its body's. A closed expression has no
    /// stored body to lift from, so it declines.
    ///
    /// A non-structural group puts `div` on the row of the code calling it (the owner's, or a
    /// lambda's), and [`Self::effects`] refuses an unassumed `div`. An assumed one may be the
    /// group's own, whose lifted equations may be inconsistent, and `assume-total` covers only
    /// top-level definitions (LR1 §2). Core rows are erased (H16), so nothing tells the group's `div`
    /// from a callee's: every group in such an owner declines. A lambda's `div` reaches its
    /// owner through the callee it is passed to (V5.1 P-1), unless that callee's parameter row
    /// already has `div` (an assumed-total callee's own): every group in such a lambda
    /// declines too ([`Body::div_absorbed`]).
    fn letrec(
        &mut self,
        b: &mut Body,
        node: &HCore,
        binds: &[HRecBind],
        body: &HCore,
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let Some(owner) = b.member else {
            return Err(unsupported(&b.who));
        };
        // V5.1 P-1: in a function argument whose row already has `div`, the group's own `div`
        // would be absorbed there too, leaving the owner none to show for it.
        let mut may_diverge = b.div_absorbed;
        if !may_diverge && self.active.contains_key(&owner) {
            let (defs, i) = self.def(owner)?;
            may_diverge = labels(&defs[i]).iter().any(|l| l == "div");
        }
        if may_diverge {
            return Err(no(format!(
                "may not terminate: a local function in {} (assume-total covers only \
                 top-level definitions)",
                b.who
            )));
        }
        let Some((at, _)) = self.locate(b, node) else {
            return Err(cannot_follow(&b.who));
        };
        // The outer values the members use, and those an outer group's member they call
        // captures: calling it passes them.
        let mut free = BTreeSet::new();
        for r in binds {
            free_vars(&r.value, binds.len() as u32, &mut free);
        }
        let mut caps = BTreeSet::new();
        for k in free {
            let Some(pos) = scope.len().checked_sub(1 + k as usize) else {
                continue;
            };
            match &scope[pos] {
                // An opaque input (V5.1 item 2) is captured as its representation, and the
                // members' uses of it apply its generate-via there.
                Entry::Val(_) | Entry::Via { .. } => {
                    caps.insert(pos);
                }
                Entry::Rec { group, .. } => caps.extend(self.groups[*group].caps.iter().copied()),
                // V5.1 P-1: a known function brings its captured values along.
                Entry::Fn(fv) => caps.extend(fv.captures.iter().copied()),
                // An alias is copied; a hidden value is not this body's to pass (a use of it
                // fails the walk), nor is a hole (V5.1 P-1), which nothing free refers to.
                Entry::Alias(..) | Entry::Hidden | Entry::Hole => {}
            }
        }
        let snapshot = scope
            .iter()
            .enumerate()
            .map(|(i, e)| match e {
                e if is_value(e) && !caps.contains(&i) => Entry::Hidden,
                e => e.clone(),
            })
            .collect();
        let mut union: Vec<u32> = binds.iter().flat_map(|r| r.tparams.clone()).collect();
        union.sort_unstable();
        union.dedup();
        let display = match b.fun {
            Some(f) => self.funs[f].display.clone(),
            None => b.who.clone(),
        };
        let gid = self.groups.len();
        self.groups.push(Rc::new(RecGroup {
            owner,
            node: at,
            tparams: binds.iter().map(|r| r.tparams.clone()).collect(),
            tys: binds.iter().map(|r| r.ty.clone()).collect(),
            arities: binds.iter().map(|r| arity(&r.value)).collect(),
            union,
            scope: snapshot,
            caps: caps.into_iter().collect(),
            who: b.who.clone(),
            display,
            axiom: b.axiom,
            checked: b.calls || b.in_lambda,
            depth: b.fun.map_or(0, |f| self.funs[f].depth),
        }));
        let mark = scope.len();
        scope.extend((0..binds.len()).map(|j| Entry::Rec {
            group: gid,
            j,
            at: None,
        }));
        let r = self.expr(b, body, scope);
        scope.truncate(mark);
        r
    }

    /// A call of member `j` of the `letrec` walk `gid` with `args` (exactly its arity; any other
    /// use is a function value): a call of its lifted instance, the captured values first.
    /// Inside the group's own values (`at`) a use is monomorphic, at their substitution. In the
    /// group's body, `inst` instantiates the member's own type parameters; the group's other
    /// type parameters (a variable only a sibling's type has) are fixed by nothing this call
    /// can see, and any type will do for them, so they are `Unit`.
    #[allow(clippy::too_many_arguments)]
    fn call_local(
        &mut self,
        b: &mut Body,
        gid: usize,
        j: usize,
        at: Option<Rc<Vec<MTy>>>,
        inst: &[HTy],
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        let (es, ts) = self.args(b, args, scope)?;
        // V5.1 P-1: a group in a div-absorbed body declines (`letrec`), so this group is an
        // outer one, and the call may close its cycle with no `div` to show for it.
        if b.div_absorbed {
            return Err(recursive_absorbed(&b.who));
        }
        let g = self.groups[gid].clone();
        if g.arities[j] != args.len() {
            return Err(fn_value(&b.who));
        }
        let subst = match at {
            Some(s) if inst.is_empty() => s.to_vec(),
            Some(_) => return Err(cannot_follow(&b.who)),
            None => {
                if inst.len() != g.tparams[j].len() {
                    return Err(cannot_follow(&b.who));
                }
                let mut s = b.subst.clone();
                for &i in &g.union {
                    let i = i as usize;
                    if s.len() <= i {
                        s.resize(i + 1, MTy::Unit);
                    }
                    s[i] = MTy::Unit;
                }
                for (&i, h) in g.tparams[j].iter().zip(inst) {
                    s[i as usize] = self.ty(h, &b.subst, None, &b.who)?;
                }
                s
            }
        };
        let mut all = Vec::with_capacity(g.caps.len() + es.len());
        for &p in &g.caps {
            if !scope.get(p).is_some_and(is_value) {
                return Err(cannot_follow(&b.who));
            }
            all.push(var_at(scope, p));
        }
        let f = self.lifted(gid, j, subst)?;
        if self.funs[f].params[g.caps.len()..] != ts[..] {
            return Err(cannot_follow(&b.who));
        }
        all.extend(es);
        Ok((MExpr::Call(f, all), self.funs[f].ret.clone()))
    }

    /// Member `j` of the `letrec` walk `gid`, lifted at substitution `subst` (LR1), registered
    /// on first sight: the captured values' types, then the member's parameters, as its
    /// parameters; displayed as the enclosing body's display, `/j`, and the member's own type
    /// arguments.
    fn lifted(&mut self, gid: usize, j: usize, subst: Vec<MTy>) -> R<FunId> {
        let key = (gid, j, subst);
        if let Some(f) = self.lifted_ix.get(&key) {
            return Ok(*f);
        }
        if self.funs.len() >= MAX_FUNS {
            return Err(no("needs too many instances"));
        }
        let (_, _, subst) = key;
        let g = self.groups[gid].clone();
        let mut params = Vec::new();
        for &p in &g.caps {
            let Some(t) = value_ty(&g.scope[p]) else {
                return Err(cannot_follow(&g.who));
            };
            params.push(t.clone());
        }
        let mut t = &g.tys[j];
        for _ in 0..g.arities[j] {
            let HTy::Fun(p, _, r) = t else {
                return Err(cannot_follow(&g.who));
            };
            let pt = self.ty(p, &subst, None, &g.who)?;
            self.sort(&pt, &g.who)?;
            params.push(pt);
            t = r;
        }
        let ret = self.ty(t, &subst, None, &g.who)?;
        self.sort(&ret, &g.who)?;
        let own: Vec<MTy> = g.tparams[j]
            .iter()
            .map(|&i| subst.get(i as usize).cloned().unwrap_or(MTy::Unit))
            .collect();
        let display = self.with_args(&format!("{}/{j}", g.display), &own);
        let f = self.funs.len();
        self.funs.push(MFun {
            member: g.owner,
            inst: subst.clone(),
            display,
            params,
            ret,
            body: MExpr::Unit,
            opaque: false,
            lifted: Some((g.node, j as u32)),
            fns: Vec::new(),
            lambda: false,
            depth: g.depth,
        });
        self.lifted_ix.insert((gid, j, subst), f);
        self.lifted_group.insert(f, gid);
        self.fresh.push(f);
        Ok(f)
    }

    /// Walks lifted instance `f`'s member value (LR1), in the scope its `letrec` had (the
    /// captured values as its leading parameters) with its group's members called at its own
    /// substitution. Its root is the enclosing body, so its sites' `NodeId`s and paths are the
    /// enclosing member's. It assumes no requires: those are the enclosing member's, on other
    /// parameters.
    fn fill_lifted(&mut self, f: FunId) -> R<()> {
        let gid = self.lifted_group[&f];
        let g = self.groups[gid].clone();
        let Some((_, j)) = self.funs[f].lifted else {
            return Err(cannot_follow(&g.who));
        };
        let (defs, i) = self.def(g.owner)?;
        let root = &defs[i].body;
        let Some(HCore::LetRec { binds, .. }) = root.preorder().get(g.node as usize).copied()
        else {
            return Err(cannot_follow(&g.who));
        };
        let subst = self.funs[f].inst.clone();
        let mut b = Body::new(Some(g.owner), Some(f), &g.who, subst.clone(), root);
        b.axiom = g.axiom;
        b.calls = g.checked;
        let at = Rc::new(subst);
        let mut scope = g.scope.clone();
        scope.extend((0..binds.len()).map(|k| Entry::Rec {
            group: gid,
            j: k,
            at: Some(at.clone()),
        }));
        let mut k = g.caps.len();
        let mut e = &binds[j as usize].value;
        while let HCore::Lam { param_ty, body } = e {
            let t = self.ty(param_ty, &b.subst, None, &g.who)?;
            if self.funs[f].params.get(k) != Some(&t) {
                return Err(cannot_follow(&g.who));
            }
            scope.push(Entry::Val(t));
            k += 1;
            e = body;
        }
        let (body, t) = self.expr(&mut b, e, &mut scope)?;
        if t != self.funs[f].ret {
            return Err(cannot_follow(&g.who));
        }
        self.funs[f].body = body;
        self.reached.entry(g.owner).or_default().extend(b.callees);
        Ok(())
    }

    /// Member `m`'s parameter and result types at `inst`, each a value sort (A4), without
    /// the parameters at `skip` (V5.1 P-1: a specialised copy's function parameters).
    fn signature_without(
        &mut self,
        m: MemberRef,
        def: &HDef,
        inst: &[MTy],
        skip: &[usize],
    ) -> R<(Vec<MTy>, MTy)> {
        let name = self.term_name(m)?;
        let mut params = Vec::new();
        let mut t = &def.scheme.ty;
        for k in 0..arity(&def.body) {
            let HTy::Fun(p, _, r) = t else {
                return Err(cannot_follow(&name));
            };
            if !skip.contains(&k) {
                let pt = self.ty(p, inst, None, &name)?;
                self.sort(&pt, &name)?;
                params.push(pt);
            }
            t = r;
        }
        let ret = self.ty(t, inst, None, &name)?;
        self.sort(&ret, &name)?;
        Ok((params, ret))
    }

    /// Member `m`'s signature at `inst`: its parameter and result types.
    fn signature(&mut self, m: MemberRef, def: &HDef, inst: &[MTy]) -> R<(Vec<MTy>, MTy)> {
        self.signature_without(m, def, inst, &[])
    }

    /// `node`'s `NodeId` in the body being walked, and its short AST path, its source text and
    /// the source map's name when the member has a source map. None for a closed expression's
    /// body.
    fn locate(&mut self, b: &mut Body, node: &HCore) -> Option<(NodeId, Option<Located>)> {
        let m = b.member?;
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
        let n = *nodes.get(&(node as *const HCore))?;
        let at = match map {
            Some(map) if (n as usize) < map.len() => Some(Located {
                path: short_path(map.name(), &map.path(n).to_string()),
                text: map.text(n),
                name: map.name().to_string(),
            }),
            _ => None,
        };
        Some((n, at))
    }

    /// Records an obligation site of `kind` at `node` of the body being walked (A1).
    fn site(&mut self, b: &mut Body, node: &HCore, kind: SiteKind) -> SiteId {
        let path = match self.locate(b, node) {
            Some((_, Some(l))) => format!("{}: {}", l.path, l.text),
            _ => b.who.clone(),
        };
        self.sites.push(Site {
            kind,
            fun: b.fun,
            path,
            in_axiom: b.axiom.is_some(),
        });
        self.sites.len() - 1
    }

    /// `m`'s requires rows, as `specs` gives them, asked once per member.
    fn rows_of(&mut self, m: MemberRef) -> Vec<(String, MemberRef)> {
        if let Some(rows) = self.requires.get(&m) {
            return rows.clone();
        }
        let rows = self.specs.requires(m);
        self.requires.insert(m, rows.clone());
        rows
    }

    /// Requires row `rm`'s function instance at arguments of types `args` (V6 A12): its type
    /// variables bound by them, any left at `Unit`; `who` names the body in reasons.
    fn row_instance(&mut self, rm: MemberRef, args: &[MTy], who: &str) -> R<FunId> {
        let (g, i) = self.def(rm)?;
        let def = &g[i];
        if arity(&def.body) != args.len() {
            return Err(cannot_follow(who));
        }
        let mut binds = vec![None; def.scheme.first_order.len()];
        let mut t = &def.scheme.ty;
        for a in args {
            let HTy::Fun(p, _, r) = t else {
                return Err(cannot_follow(who));
            };
            if !self.unify(p, a, &mut binds, None, who)? {
                return Err(cannot_follow(who));
            }
            t = r;
        }
        let inst = binds.into_iter().map(|t| t.unwrap_or(MTy::Unit)).collect();
        let f = self.instance(rm, def, inst, false)?;
        if self.funs[f].params != args || self.funs[f].ret != MTy::Bool {
            return Err(cannot_follow(who));
        }
        Ok(f)
    }

    /// Registers member `m`'s requires rows as assumptions of body `fun` (None: the
    /// definition's own), whose parameters have types `params` (V6 A18, A19).
    fn assume_requires(
        &mut self,
        m: MemberRef,
        fun: Option<FunId>,
        params: &[MTy],
        who: &str,
    ) -> R<()> {
        for (_, rm) in self.rows_of(m) {
            let f = self.row_instance(rm, params, who)?;
            self.assumes.push((fun, f));
        }
        Ok(())
    }

    /// The call site (V6 A12) of the call `node` of `m`, with arguments of types `args`, in a
    /// definition's own body or a `letrec` member lifted from it (LR1): recorded when `m` has
    /// requires rows (each row's instance registered at the arguments' types).
    fn call_site(
        &mut self,
        b: &mut Body,
        node: &HCore,
        m: MemberRef,
        f: FunId,
        args: &[MTy],
    ) -> R<Option<CallSiteId>> {
        let rows = self.rows_of(m);
        if rows.is_empty() {
            return Ok(None);
        }
        let Some((at, located)) = self.locate(b, node) else {
            debug_assert!(false, "a call in {} is not in its body", b.who);
            return Ok(None);
        };
        let mut requires = Vec::with_capacity(rows.len());
        for (row, rm) in rows {
            requires.push((row, self.row_instance(rm, args, &b.who)?));
        }
        let callee = self.term_name(m)?;
        // Below the member's name, which an equal member under another name shares.
        let path = located
            .map(|l| {
                l.path
                    .strip_prefix(l.name.as_str())
                    .map_or(l.path.as_str(), |r| r.trim_start_matches('/'))
                    .to_string()
            })
            .unwrap_or_default();
        self.calls.push(CallSite {
            path,
            fun: b.fun,
            target: f,
            in_axiom: false,
            node: at,
            callee,
            requires,
            args: args.to_vec(),
        });
        Ok(Some(self.calls.len() - 1))
    }

    /// V5.1 item 3: the call `node` of instance `f` of `m` (which has requires rows), with
    /// arguments of types `args`, in body `b` of a property program, recorded as a call site
    /// with no rows yet: `finish` gives it `f`'s rows when it assumes them.
    fn obligation_call(
        &mut self,
        b: &mut Body,
        node: &HCore,
        m: MemberRef,
        f: FunId,
        args: &[MTy],
    ) -> R<CallSiteId> {
        let (at, path) = match self.locate(b, node) {
            Some((at, Some(l))) => (at, format!("{}: {}", l.path, l.text)),
            Some((at, None)) => (at, b.who.clone()),
            None => (0, b.who.clone()),
        };
        let callee = self.term_name(m)?;
        self.calls.push(CallSite {
            path,
            fun: b.fun,
            target: f,
            in_axiom: b.axiom.is_some(),
            node: at,
            callee,
            requires: Vec::new(),
            args: args.to_vec(),
        });
        Ok(self.calls.len() - 1)
    }
}

/// Where a node is in its member's source: its short AST path, its source text, and the
/// source map's name (the start of the path).
struct Located {
    path: String,
    text: String,
    name: String,
}

/// Longest site path kept whole; past it, [`short_path`] abbreviates.
const PATH_WIDTH: usize = 200;

/// `path` (an AST path under member `name`), abbreviated past [`PATH_WIDTH`] to the name, its
/// first 3 and last 3 segments: `name/body/fn-body/then/…/else/else/else`.
fn short_path(name: &str, path: &str) -> String {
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

/// V5.1 P-1: a call in a div-absorbed body ([`Body::div_absorbed`]) that may close a recursive
/// cycle: its `div` was absorbed too, so nothing says it terminates.
fn recursive_absorbed(who: &str) -> NotAttempted {
    no(format!(
        "may not terminate: a recursive call in a function argument whose div a callee's \
         parameter absorbs, in {who}"
    ))
}

/// The free de Bruijn indices of `e` under `depth` binders, as indices outside them.
fn free_vars(e: &HCore, depth: u32, out: &mut BTreeSet<u32>) {
    match e {
        HCore::Var { index, .. } => {
            if *index >= depth {
                out.insert(index - depth);
            }
        }
        HCore::Lit(_)
        | HCore::Ref { .. }
        | HCore::Builtin { .. }
        | HCore::Op { .. }
        | HCore::Hole { .. } => {}
        HCore::Ctor { args, .. } => args.iter().for_each(|a| free_vars(a, depth, out)),
        HCore::App(f, a) => {
            free_vars(f, depth, out);
            free_vars(a, depth, out);
        }
        HCore::Lam { body, .. } => free_vars(body, depth + 1, out),
        HCore::Let { value, body, .. } => {
            free_vars(value, depth, out);
            free_vars(body, depth + 1, out);
        }
        HCore::LetRec { binds, body } => {
            let d = depth + binds.len() as u32;
            for r in binds {
                free_vars(&r.value, d, out);
            }
            free_vars(body, d, out);
        }
        HCore::If(c, t, f) => {
            free_vars(c, depth, out);
            free_vars(t, depth, out);
            free_vars(f, depth, out);
        }
        HCore::Match { scrut, arms, .. } => {
            free_vars(scrut, depth, out);
            for (p, body) in arms {
                free_vars(body, depth + pattern_binders(p), out);
            }
        }
        HCore::Quote(x) | HCore::Splice(x) => free_vars(x, depth, out),
        HCore::Handle {
            body, clauses, ret, ..
        } => {
            free_vars(body, depth, out);
            clauses.iter().for_each(|c| free_vars(c, depth, out));
            if let Some(r) = ret {
                free_vars(r, depth, out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two laws over `Sh`, which holds a `Duo`: `la` reaches `Duo` first, `lb` reaches `Sh`
    /// first, so the two programs number them differently.
    const SRC: &str = "(data Duo (D Int Bool))
(data Sh (Pt Int) (Box Bool Duo))
(law la (fn (q s) (match q ((D n b) (match s ((Pt m) b) ((Box c r) c))))))
(law lb (fn (s) (match s ((Pt m) true) ((Box c r) c))))";

    fn program(c: &Codebase, law: &str) -> Program {
        let p = c
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == law)
            .unwrap();
        property(c, p.member, &p.name, None).unwrap()
    }

    fn data(p: &Program, display: &str) -> DataId {
        p.datas.iter().position(|d| d.display == display).unwrap()
    }

    #[test]
    fn a_literal_takes_the_target_programs_data_ids_and_positions() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(SRC).unwrap_or_else(|d| panic!("{d:?}"));
        let (a, b) = (program(&c, "la"), program(&c, "lb"));
        let (duo_a, sh_a) = (data(&a, "Duo"), data(&a, "Sh"));
        let (duo_b, sh_b) = (data(&b, "Duo"), data(&b, "Sh"));
        assert_ne!((duo_a, sh_a), (duo_b, sh_b), "the programs must differ");
        let duo = a.datas[duo_a].member;
        let sh = a.datas[sh_a].member;
        // `Box true (D 3 false)`, as decoded from program `a`'s model.
        let v = SVal::Ctor {
            ty: sh,
            index: 1,
            args: vec![
                SVal::Bool(true),
                SVal::Ctor {
                    ty: duo,
                    index: 0,
                    args: vec![SVal::Int(3), SVal::Bool(false)],
                },
            ],
        };
        let want = MExpr::Ctor(
            sh_b,
            1,
            vec![
                MExpr::Bool(true),
                MExpr::Ctor(duo_b, 0, vec![MExpr::Int(3), MExpr::Bool(false)]),
            ],
        );
        assert_eq!(literal(&b, &MTy::Data(sh_b), &v), Some(want));
        assert_eq!(
            literal(&b, &MTy::Char, &SVal::Char('x')),
            Some(MExpr::Char('x'))
        );
        assert_eq!(literal(&b, &MTy::Unit, &SVal::Unit), Some(MExpr::Unit));
    }

    #[test]
    fn a_literal_that_does_not_fit_is_none() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(SRC).unwrap_or_else(|d| panic!("{d:?}"));
        let b = program(&c, "lb");
        let sh_b = data(&b, "Sh");
        let sh = b.datas[sh_b].member;
        let duo = b.datas[data(&b, "Duo")].member;
        let t = MTy::Data(sh_b);
        let ctor = |ty, index, args| SVal::Ctor { ty, index, args };
        // Another data member.
        let wrong_member = ctor(duo, 0, vec![SVal::Int(1), SVal::Bool(true)]);
        assert_eq!(literal(&b, &t, &wrong_member), None);
        // A constructor index the instance does not have.
        assert_eq!(literal(&b, &t, &ctor(sh, 7, vec![SVal::Int(1)])), None);
        // `Pt` with two fields.
        let arity = ctor(sh, 0, vec![SVal::Int(1), SVal::Int(2)]);
        assert_eq!(literal(&b, &t, &arity), None);
        // A field of the wrong type, and a scalar of the wrong type.
        assert_eq!(literal(&b, &t, &ctor(sh, 0, vec![SVal::Bool(true)])), None);
        assert_eq!(literal(&b, &MTy::Bool, &SVal::Int(0)), None);
        assert_eq!(literal(&b, &MTy::Int, &wrong_member), None);
    }
}
