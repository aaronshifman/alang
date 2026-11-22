//! What is known when checking a batch of definitions: types, constructors, built-ins, globals.

use std::collections::BTreeMap;

use crate::ty::{Scheme, Ty};
use crate::unify::ConInfo;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorInfo {
    pub name: String,
    pub type_name: String,
    /// Position among the type's constructors (its runtime tag). Indexes are compacted when a
    /// constructor with errors is skipped, so never derive source paths from `index`, and never
    /// store a declaration that had errors.
    pub index: usize,
    /// Field types; `Gen(i)` is the data type's i-th parameter.
    pub fields: Vec<Ty>,
    /// `(forall (params) (-> fields... (T params)))`.
    pub scheme: Scheme,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataInfo {
    pub name: String,
    pub params: Vec<String>,
    pub ctors: Vec<CtorInfo>,
    /// No constructor field contains a function, assuming the parameters are first-order.
    pub first_order: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeInfo {
    Builtin { arity: usize },
    Data(DataInfo),
}

impl TypeInfo {
    pub fn arity(&self) -> usize {
        match self {
            TypeInfo::Builtin { arity } => *arity,
            TypeInfo::Data(d) => d.params.len(),
        }
    }
}

pub const BUILTIN_TYPES: &[(&str, usize)] = &[
    ("Int", 0),
    ("Float", 0),
    ("Bool", 0),
    ("Char", 0),
    ("String", 0),
    ("Unit", 0),
    ("Array", 1),
    ("Ref", 1),
];

#[derive(Debug, Clone)]
pub struct Env {
    pub types: BTreeMap<String, TypeInfo>,
    /// Constructor name → (type name, constructor index).
    pub ctors: BTreeMap<String, (String, usize)>,
    pub builtins: BTreeMap<String, Scheme>,
    pub globals: BTreeMap<String, Scheme>,
}

impl Env {
    /// Built-in types and functions; no user definitions.
    pub fn new() -> Env {
        let types = BUILTIN_TYPES
            .iter()
            .map(|(n, arity)| (n.to_string(), TypeInfo::Builtin { arity: *arity }))
            .collect();
        let mut env = Env {
            types,
            ctors: BTreeMap::new(),
            builtins: BTreeMap::new(),
            globals: BTreeMap::new(),
        };
        env.builtins = crate::builtins::builtin_schemes(&env);
        env
    }

    pub fn data(&self, name: &str) -> Option<&DataInfo> {
        match self.types.get(name)? {
            TypeInfo::Data(d) => Some(d),
            TypeInfo::Builtin { .. } => None,
        }
    }

    pub fn ctor(&self, name: &str) -> Option<&CtorInfo> {
        let (type_name, index) = self.ctors.get(name)?;
        self.data(type_name)?.ctors.get(*index)
    }
}

impl Default for Env {
    fn default() -> Self {
        Env::new()
    }
}

impl ConInfo for Env {
    fn con_first_order(&self, name: &str) -> bool {
        self.data(name).is_none_or(|d| d.first_order)
    }
}
