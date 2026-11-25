//! The surface AST: what the agent writes, before name resolution and type checking.

pub type Name = String;

#[derive(Debug, Clone, PartialEq)]
pub enum TopLevel {
    Data(DataDecl),
    Def(DefDecl),
}

impl TopLevel {
    pub fn name(&self) -> &str {
        match self {
            TopLevel::Data(d) => &d.name,
            TopLevel::Def(d) => &d.name,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct DataDecl {
    pub name: Name,
    pub params: Vec<Name>,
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
}

/// An effect row as written: `[]`, `[io st]`, `[io st | e]`, or a bare row variable `e`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffRow {
    /// In source order, no duplicates.
    pub labels: Vec<Name>,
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
}

#[derive(Debug, Clone, PartialEq)]
pub struct Arm {
    pub pat: Pattern,
    pub rhs: Expr,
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

/// `(spec NAME : TYPE (prop PNAME EXPR) ...)`: the type the definition `NAME` must have and the
/// properties it must satisfy. Inside each property, `NAME` is the implementation under test.
#[derive(Debug, Clone, PartialEq)]
pub struct SpecDecl {
    pub name: Name,
    pub ty: Type,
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
}

impl Form {
    /// The data type, definition or law the form binds, or the definition a spec specifies.
    pub fn name(&self) -> &str {
        match self {
            Form::Top(t) => t.name(),
            Form::Spec(s) => &s.name,
            Form::Law(l) => &l.name,
            Form::Refines(r) => &r.name,
            Form::AssumeTotal(a) => &a.name,
        }
    }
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
