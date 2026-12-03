//! The surface AST: what the agent writes, before name resolution and type checking.

pub type Name = String;

#[derive(Debug, Clone, PartialEq)]
pub enum TopLevel {
    Data(DataDecl),
    Def(DefDecl),
    Effect(EffectDecl),
}

impl TopLevel {
    pub fn name(&self) -> &str {
        match self {
            TopLevel::Data(d) => &d.name,
            TopLevel::Def(d) => &d.name,
            TopLevel::Effect(e) => &e.name,
        }
    }
}

/// `(effect NAME OP… LAW…)` / `(effect (NAME P…) OP… LAW…)`.
#[derive(Debug, Clone, PartialEq)]
pub struct EffectDecl {
    pub name: Name,
    pub params: Vec<Name>,
    pub ops: Vec<OpDecl>,
    /// `(law NAME (fn (x…) BOOL))` rows (V8). They are split off into `Form::EffectLaw` before
    /// a batch is resolved (`split_effect_laws`), so the stored effect has none.
    pub laws: Vec<LawDecl>,
}

/// `(op : (-> ARG… RESULT))`. `sig` is always `Type::Fun` (the parser checks).
#[derive(Debug, Clone, PartialEq)]
pub struct OpDecl {
    pub name: Name,
    pub sig: Type,
}

/// `(opaque)`, `(generate-via f)` and `(canonical-via g)`: before the constructors, each at
/// most once (L1 spec §3). The via names are term references, resolved like any other.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct DataOptions {
    pub opaque: bool,
    pub generate_via: Option<Name>,
    pub canonical_via: Option<Name>,
}

impl DataOptions {
    pub fn is_empty(&self) -> bool {
        !self.opaque && self.generate_via.is_none() && self.canonical_via.is_none()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct DataDecl {
    pub name: Name,
    pub params: Vec<Name>,
    pub options: DataOptions,
    pub ctors: Vec<CtorDecl>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CtorDecl {
    /// `(Cons a (List a))`: the result type is the declared type applied to its parameters.
    Plain { name: Name, fields: Vec<Type> },
    /// `(Lit : (-> Int (Expr Int)))`: a full signature whose result may refine the parameters.
    Gadt { name: Name, sig: Type },
}

#[derive(Debug, Clone, PartialEq)]
pub struct DefDecl {
    pub name: Name,
    pub ann: Option<Type>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Type {
    Var(Name),
    Con(Name, Vec<Type>),
    Fun(Vec<Type>, Box<Type>),
    Forall(Vec<Name>, Box<Type>),
    /// `(! ROW T)`: the effects of the innermost arrow whose result this is. Only valid as the
    /// result of `->` (the checker reports `type.misplaced_effect` elsewhere).
    Eff(EffRow, Box<Type>),
    /// A row as a type application's argument: `(Handler [io | e])`.
    Row(EffRow),
}

/// One label of a row as written.
#[derive(Debug, Clone, PartialEq)]
pub enum EffLabel {
    /// `io`, `st`, … (an unknown one is `type.unknown_effect`).
    Builtin(Name),
    /// `Log` or `(State Int)`: a user effect and its type arguments.
    User(Name, Vec<Type>),
}

impl EffLabel {
    /// The label's name: the builtin label, or the user effect's name.
    pub fn name(&self) -> &str {
        match self {
            EffLabel::Builtin(n) | EffLabel::User(n, _) => n,
        }
    }
}

/// An effect row as written: `[]`, `[io st]`, `[io (State Int) | e]`, or a bare row variable `e`.
#[derive(Debug, Clone, PartialEq)]
pub struct EffRow {
    /// In source order, no duplicate names.
    pub labels: Vec<EffLabel>,
    /// The row variable after `|` (or the whole row when there are no labels).
    pub tail: Option<Name>,
}

/// `(assume-total NAME)`: a stored claim that definition NAME terminates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumeDecl {
    pub name: Name,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    Int(i64),
    Float(f64),
    Str(String),
    Char(char),
    Bytes(Vec<u8>),
    Bool(bool),
    Unit,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Lit(Lit),
    Var(Name),
    /// Constructor application; nullary constructors are `(Nil)` with no args.
    Ctor(Name, Vec<Expr>),
    App(Box<Expr>, Vec<Expr>),
    /// Parameters; `_` is an unused parameter.
    Fn(Vec<Name>, Box<Expr>),
    /// Sequential bindings (each sees the previous ones).
    Let(Vec<(Name, Expr)>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    /// The type is boxed so `Expr` stays small: deep expressions recurse through it.
    The(Box<Type>, Box<Expr>),
    Quote(Box<Expr>),
    Splice(Box<Expr>),
    /// `(handle BODY CLAUSE… [(return (x) EXPR)])` (boxed: keeps `Expr` small).
    Handle(Box<Handle>),
    /// `(letrec ((NAME [: TYPE] (fn …)) …) BODY)` (LR1): mutually recursive local functions,
    /// each in scope in every binding and in the body (boxed: keeps `Expr` small).
    LetRec(Box<LetRec>),
    /// `?` or `?name`: code not written yet (TH1). It type-checks as a fresh type variable and
    /// faults `eval.hole` if it is reached.
    Hole(Hole),
}

/// `(letrec ((NAME [: TYPE] (fn …)) …) BODY)`.
#[derive(Debug, Clone, PartialEq)]
pub struct LetRec {
    pub binds: Vec<RecBind>,
    pub body: Expr,
}

/// One `letrec` binding. `value` is always an `Expr::Fn` (the parser checks).
#[derive(Debug, Clone, PartialEq)]
pub struct RecBind {
    pub name: Name,
    pub ann: Option<Type>,
    pub value: Expr,
}

/// `(handle BODY CLAUSE… [(return (x) EXPR)])`.
#[derive(Debug, Clone, PartialEq)]
pub struct Handle {
    pub body: Expr,
    pub clauses: Vec<Clause>,
    pub ret: Option<RetClause>,
}

/// `(OP (A… K) EXPR)`: `K` binds the resumption.
#[derive(Debug, Clone, PartialEq)]
pub struct Clause {
    pub op: Name,
    pub params: Vec<Name>,
    pub resume: Name,
    pub body: Expr,
}

/// `(return (x) EXPR)`.
#[derive(Debug, Clone, PartialEq)]
pub struct RetClause {
    pub param: Name,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Arm {
    pub pat: Pattern,
    pub rhs: Expr,
}

/// A typed hole. `index` is 1-based, in pre-order of the expression `expr_from` converted
/// (`number_holes`): the order `view` prints the holes in. Holes with the same `name` in one
/// definition are one hole.
#[derive(Debug, Clone, PartialEq)]
pub struct Hole {
    pub name: Option<Name>,
    pub index: u32,
}

impl Hole {
    /// `?acc` for a named hole, `?3` for an anonymous one.
    pub fn label(&self) -> String {
        match &self.name {
            Some(n) => format!("?{n}"),
            None => format!("?{}", self.index),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Pattern {
    Wild,
    Var(Name),
    Lit(Lit),
    Ctor(Name, Vec<Pattern>),
}

/// One named property of a spec: a function from generated inputs to `Bool`.
#[derive(Debug, Clone, PartialEq)]
pub struct PropDecl {
    pub name: Name,
    pub body: Expr,
}

/// One named precondition of a spec: a pure, total function from the subject's inputs to `Bool`
/// that callers must ensure and that filters the properties' generated inputs (V6).
#[derive(Debug, Clone, PartialEq)]
pub struct RequiresDecl {
    pub name: Name,
    pub body: Expr,
}

/// `(spec NAME : TYPE ROW ...)`, each row `(prop PNAME EXPR)` or `(requires RNAME EXPR)`: the type
/// the definition `NAME` must have, the preconditions its callers must ensure, and the properties
/// it must satisfy. Inside each property, `NAME` is the implementation under test.
#[derive(Debug, Clone, PartialEq)]
pub struct SpecDecl {
    pub name: Name,
    pub ty: Type,
    pub requires: Vec<RequiresDecl>,
    pub props: Vec<PropDecl>,
}

/// `(law NAME EXPR)`: a free-standing property.
#[derive(Debug, Clone, PartialEq)]
pub struct LawDecl {
    pub name: Name,
    pub body: Expr,
}

/// `(refines NAME F M [via ABS] [when INV])`: a law saying the implementation `F` agrees with the
/// model `M`, comparing through `ABS` where their types differ, on representations `INV` accepts.
#[derive(Debug, Clone, PartialEq)]
pub struct RefinesDecl {
    pub name: Name,
    /// F, the implementation.
    pub imp: Name,
    /// M, the model.
    pub model: Name,
    /// ABS, the abstraction function.
    pub via: Option<Name>,
    /// INV, the representation invariant (only with `via`).
    pub when: Option<Name>,
}

/// One law of an effect, as stored: `(effect-law EFFECT NAME BODY)`, the row `EFFECT/NAME`.
#[derive(Debug, Clone, PartialEq)]
pub struct EffectLawDecl {
    pub effect: Name,
    pub law: LawDecl,
}

/// `(conforms HANDLER EFFECT [LAW])`: HANDLER satisfies EFFECT's laws (all of them, or LAW,
/// which is how each stored row reads).
#[derive(Debug, Clone, PartialEq)]
pub struct ConformsDecl {
    pub handler: Name,
    pub effect: Name,
    pub law: Option<Name>,
}

/// Anything `define` and `update` accept: code, or a spec or law about code.
#[derive(Debug, Clone, PartialEq)]
pub enum Form {
    Top(TopLevel),
    Spec(SpecDecl),
    Law(LawDecl),
    /// `(refines …)`: stored and checked as a law.
    Refines(RefinesDecl),
    /// `(assume-total NAME)`: a claim that the definition NAME terminates.
    AssumeTotal(AssumeDecl),
    /// `(effect-law E L BODY)`: one law of the effect E, split off its declaration.
    EffectLaw(EffectLawDecl),
    /// `(conforms H E [L])`: a claim that the handler H satisfies E's laws.
    Conforms(ConformsDecl),
}

impl Form {
    /// The data type, definition or law the form binds, or the definition a spec specifies. An
    /// effect law's rows hang off its effect, and a `conforms`'s off its handler.
    pub fn name(&self) -> &str {
        match self {
            Form::Top(t) => t.name(),
            Form::Spec(s) => &s.name,
            Form::Law(l) => &l.name,
            Form::Refines(r) => &r.name,
            Form::AssumeTotal(a) => &a.name,
            Form::EffectLaw(l) => &l.effect,
            Form::Conforms(c) => &c.handler,
        }
    }
}

/// Moves each effect's law rows out into `Form::EffectLaw`s right after it, in order.
pub fn split_effect_laws(forms: Vec<Form>) -> Vec<Form> {
    let mut out = Vec::with_capacity(forms.len());
    for f in forms {
        match f {
            Form::Top(TopLevel::Effect(mut e)) => {
                let laws = std::mem::take(&mut e.laws);
                let name = e.name.clone();
                out.push(Form::Top(TopLevel::Effect(e)));
                out.extend(laws.into_iter().map(|law| {
                    Form::EffectLaw(EffectLawDecl {
                        effect: name.clone(),
                        law,
                    })
                }));
            }
            other => out.push(other),
        }
    }
    out
}

/// The reported (and stored) name of property `prop` of the spec for `target`.
pub fn prop_name(target: &str, prop: &str) -> String {
    format!("{target}/{prop}")
}

/// The directives at the top of a `define`/`update`/`eval` source (namespaces spec §3).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Directives {
    /// `(namespace NS)`: where the batch's definitions go, searched first.
    pub namespace: Option<Name>,
    /// `(use NS)`, in order: more namespaces to search.
    pub uses: Vec<Name>,
}

/// A source's directives and forms.
#[derive(Debug, Clone, PartialEq)]
pub struct Batch {
    pub directives: Directives,
    pub forms: Vec<Form>,
}
