//! What is known when checking a batch of definitions: types, constructors, built-ins, globals.

use std::collections::{BTreeMap, BTreeSet};

use crate::effects::Labels;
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
    /// Field types; `Gen(i)` is the i-th variable of `scheme`.
    pub fields: Vec<Ty>,
    /// The arguments of the constructor's result type, in terms of `scheme`'s variables. For an
    /// ordinary constructor these are exactly the data type's parameters, `Gen(0..n)`.
    pub result: Vec<Ty>,
    /// `(forall (vars) (-> fields... (T result...)))`. For an ordinary constructor the variables
    /// are the data type's parameters.
    pub scheme: Scheme,
}

impl CtorInfo {
    /// Whether matching this constructor can refine types: its result arguments are not all
    /// distinct scheme variables (a GADT constructor such as `Lit : (-> Int (Expr Int))`).
    pub fn refines(&self) -> bool {
        let mut seen = Vec::new();
        let mut seen_rows = Vec::new();
        !self.result.iter().all(|r| match r {
            Ty::Gen(i) if !seen.contains(i) => {
                seen.push(*i);
                true
            }
            // A row parameter (H10): rows never refine.
            Ty::Row(l, u, Some(tail)) if l.is_empty() && u.is_empty() => match **tail {
                Ty::RowGen(j) if !seen_rows.contains(&j) => {
                    seen_rows.push(j);
                    true
                }
                _ => false,
            },
            _ => false,
        })
    }

    /// Per scheme variable: whether it appears in no result argument (an existential type).
    pub fn existentials(&self) -> Vec<bool> {
        (0..self.scheme.vars.len() as u32)
            .map(|i| !self.result.iter().any(|r| mentions_gen(r, i)))
            .collect()
    }
}

fn mentions_gen(t: &Ty, i: u32) -> bool {
    match t {
        Ty::Gen(j) => *j == i,
        Ty::Con(_, xs) => xs.iter().any(|x| mentions_gen(x, i)),
        Ty::Fun(a, e, r) => mentions_gen(a, i) || mentions_gen(e, i) || mentions_gen(r, i),
        Ty::Row(_, u, _) => u.iter().flat_map(|u| &u.args).any(|x| mentions_gen(x, i)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => false,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataInfo {
    pub name: String,
    pub params: Vec<String>,
    pub ctors: Vec<CtorInfo>,
    /// One per parameter: whether it is an effect row (H10), inferred from its uses. Type
    /// parameters are a constructor scheme's `Gen(0..)` and row parameters its `RowGen(0..)`,
    /// each in parameter order.
    pub row_params: Vec<bool>,
    /// No constructor field contains a function, assuming the parameters are first-order, and
    /// the type has no row parameter or existential. Not eq legality (see
    /// `ConInfo::con_structural`, which a canonical-via type passes even when this is false):
    /// `heap_safe` relies on it meaning "holds no function".
    pub first_order: bool,
    /// A type of its own recursive group occurs in a negative position of one of its
    /// constructors' fields, so matching it can tie a recursive knot (`div`). Derived from the
    /// constructors by `data::mark_negative`, never stored or hashed.
    pub negative: bool,
    /// `(opaque)`: constructors usable only in the type's namespace and its `internal` ones.
    pub opaque: bool,
    /// Full name of the `(generate-via f)` definition.
    pub generate_via: Option<String>,
    /// Full name of the `(canonical-via g)` definition.
    pub canonical_via: Option<String>,
    /// Derived from `generate_via`'s scheme (`via::attach_via_ctors`), never stored or hashed:
    /// the one "constructor" generation uses, named f, with f's argument as its field (A2).
    pub via_ctor: Option<Box<CtorInfo>>,
}

impl DataInfo {
    /// The scheme variable of each parameter: `Gen(i)` for the i-th type parameter, or the row
    /// `[| RowGen(j)]` for the j-th row parameter. A plain constructor's result arguments.
    pub fn param_vars(&self) -> Vec<Ty> {
        param_vars(&self.row_params)
    }

    /// The parameter position of the scheme variable `Gen(i)`.
    pub fn gen_param(&self, i: u32) -> Option<usize> {
        self.row_params
            .iter()
            .enumerate()
            .filter(|(_, row)| !**row)
            .nth(i as usize)
            .map(|(p, _)| p)
    }
}

/// `DataInfo::param_vars` for parameters of these kinds.
pub(crate) fn param_vars(row_params: &[bool]) -> Vec<Ty> {
    let (mut gens, mut rows) = (0, 0);
    row_params
        .iter()
        .map(|row| {
            if *row {
                rows += 1;
                Ty::open_row(Labels::EMPTY, Ty::RowGen(rows - 1))
            } else {
                gens += 1;
                Ty::Gen(gens - 1)
            }
        })
        .collect()
}

/// One operation of a user effect (H5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpInfo {
    pub name: String,
    /// Argument types (n of them; empty for `(-> R)`), in terms of the effect's parameters
    /// `Gen(i)`.
    pub params: Vec<Ty>,
    pub result: Ty,
    /// `forall p… ρ ρ1…ρ(n-1). A1 -[ρ1]-> … An -[E p… | ρ]-> R`; with no arguments,
    /// `Unit -[E p… | ρ]-> R`.
    pub scheme: Scheme,
}

/// A user effect declaration (`(effect (E p…) (op : (-> A… R))…)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectInfo {
    pub name: String,
    pub params: Vec<String>,
    pub ops: Vec<OpInfo>,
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
    ("Bytes", 0),
    ("Unit", 0),
    ("Array", 1),
    ("Ref", 1),
    ("Code", 1),
    ("Task", 1),
    ("Scope", 0),
    ("Chan", 1),
    ("Mutex", 1),
    ("Conn", 0),
    ("Listener", 0),
    ("TlsConn", 0),
];

/// Built-in types whose values have identity but no structure: eq, compare, hash and show
/// reject them (they are not first-order).
pub const OPAQUE_TYPES: &[&str] = &[
    "Task", "Scope", "Chan", "Mutex", "Conn", "Listener", "TlsConn",
];

#[derive(Debug, Clone)]
pub struct Env {
    pub types: BTreeMap<String, TypeInfo>,
    /// Constructor name → (type name, constructor index).
    pub ctors: BTreeMap<String, (String, usize)>,
    pub builtins: BTreeMap<String, Scheme>,
    pub globals: BTreeMap<String, Scheme>,
    /// Evaluation labels of non-value globals, only when non-empty.
    pub effects: BTreeMap<String, Labels>,
    /// Definitions assumed total (`assume-total`, plan A11) in the batch being checked: users
    /// see their result spines, and what evaluating them does, without `div` (`strip_div`: an
    /// argument's `div` still reaches them).
    pub assumed: BTreeSet<String>,
    /// Definitions whose own body reads a value that may be a function out of mutable or shared
    /// storage (`effects::core_reads_function`): an assumption about one removes nothing. A
    /// read in a helper it calls is not its own: that helper's `div` is still removed.
    pub heap_readers: BTreeSet<String>,
    /// User effects by full name.
    pub effect_decls: BTreeMap<String, EffectInfo>,
    /// Operation full name → (effect name, operation index).
    pub ops: BTreeMap<String, (String, usize)>,
}

impl Env {
    /// Built-in types and functions, plus the prelude data types; no user definitions.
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
            effects: BTreeMap::new(),
            assumed: BTreeSet::new(),
            heap_readers: BTreeSet::new(),
            effect_decls: BTreeMap::new(),
            ops: BTreeMap::new(),
        };
        crate::prelude::add_prelude(&mut env);
        env.builtins = crate::builtins::builtin_schemes(&env);
        env
    }

    /// Applies the assumption that `name` terminates to its entry, if it has one: `div` leaves
    /// its result spine and its evaluation labels. Its stored scheme is not changed. Nothing
    /// leaves a heap reader's (`heap_readers`).
    pub fn assume_total(&mut self, name: &str) {
        if self.heap_readers.contains(name) {
            return;
        }
        if let Some(s) = self.globals.get(name) {
            let stripped = crate::effects::strip_div(self, s);
            self.globals.insert(name.to_string(), stripped);
        }
        if let Some(l) = self.effects.get(name).map(|l| l.minus(Labels::DIV)) {
            if l.is_empty() {
                self.effects.remove(name);
            } else {
                self.effects.insert(name.to_string(), l);
            }
        }
    }

    pub fn data(&self, name: &str) -> Option<&DataInfo> {
        match self.types.get(name)? {
            TypeInfo::Data(d) => Some(d),
            TypeInfo::Builtin { .. } => None,
        }
    }

    pub fn effect(&self, name: &str) -> Option<&EffectInfo> {
        self.effect_decls.get(name)
    }

    /// The operation named `name`: its effect and its index there.
    pub fn op(&self, name: &str) -> Option<(&EffectInfo, usize)> {
        let (effect, index) = self.ops.get(name)?;
        Some((self.effect(effect)?, *index))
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
    // Structural, not "holds no function": a canonical-via type is compared through its
    // canonical view, which `check_via` keeps structural. Recomputed on demand, like sendable.
    fn con_structural(&self, name: &str) -> bool {
        !OPAQUE_TYPES.contains(&name) && self.data_structural(name, &mut Vec::new())
    }
    // Recomputed on demand rather than stored, so nothing new is encoded for stored images.
    // Cheap, because only boundary variables are sendable.
    fn con_sendable(&self, name: &str) -> bool {
        self.data_sendable(name, &mut Vec::new())
    }
}

impl Env {
    /// Whether `t` mentions no Ref or Array, assuming type parameters are sendable. `seen` breaks
    /// recursion through data types (assumed sendable while being checked).
    fn ty_sendable(&self, t: &Ty, seen: &mut Vec<String>) -> bool {
        match t {
            Ty::Con(n, xs) => {
                self.data_sendable(n, seen) && xs.iter().all(|x| self.ty_sendable(x, seen))
            }
            Ty::Fun(a, _, r) => self.ty_sendable(a, seen) && self.ty_sendable(r, seen),
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => true,
        }
    }

    /// Whether data type `name`, applied to structural arguments, has a structure eq, compare,
    /// hash and show can walk: it has a canonical-via (whose view `check_via` keeps
    /// structural), or no row parameter, no existential and only structural fields. A type
    /// that is not data is structural unless it is an identity-only built-in. `seen` breaks
    /// recursion (assumed structural while being checked).
    ///
    /// A canonical-via is trusted here before `check_via` has validated it: a batch's eq uses
    /// are inferred before `check_options` runs. That is sound because a refused option always
    /// fails the whole batch: `check_program_with` returns every `check_options` error as
    /// `Err`, the store's two-pass define (a `ViaChecks::Defer` data pass, then the code pass
    /// with the batch's types as `Declared`) fails on the code pass's errors, and the store's
    /// re-validations (`via::revalidate_users`, `Watch::after`) refuse the batch. A propagated
    /// definition whose check fails goes to todo with its batch, leaving the stored, validated
    /// option in place.
    fn data_structural(&self, name: &str, seen: &mut Vec<String>) -> bool {
        let Some(d) = self.data(name) else {
            return !OPAQUE_TYPES.contains(&name);
        };
        // First-order data (no function, row parameter or existential) is structural.
        if d.first_order || d.canonical_via.is_some() || seen.iter().any(|s| s == name) {
            return true;
        }
        if d.row_params.contains(&true) {
            return false;
        }
        seen.push(name.to_string());
        d.ctors.iter().all(|c| {
            !c.existentials().contains(&true)
                && c.fields.iter().all(|f| self.ty_structural(f, seen))
        })
    }

    fn ty_structural(&self, t: &Ty, seen: &mut Vec<String>) -> bool {
        match t {
            Ty::Fun(..) => false,
            Ty::Con(n, xs) => {
                self.data_structural(n, seen) && xs.iter().all(|x| self.ty_structural(x, seen))
            }
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => true,
        }
    }

    fn data_sendable(&self, name: &str, seen: &mut Vec<String>) -> bool {
        let Some(d) = self.data(name) else {
            return name != "Ref" && name != "Array";
        };
        if seen.iter().any(|s| s == name) {
            return true;
        }
        seen.push(name.to_string());
        d.ctors
            .iter()
            .all(|c| c.fields.iter().all(|f| self.ty_sendable(f, seen)))
    }
}
