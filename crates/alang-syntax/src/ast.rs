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
    The(Type, Box<Expr>),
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
