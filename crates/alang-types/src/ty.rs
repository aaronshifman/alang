//! Types used during inference, and the store that owns unification variables and skolems.

use std::ops::Deref;
use std::rc::Rc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TvId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// A unification variable; its binding lives in `Tvs`.
    Var(TvId),
    /// A rigid type variable from an annotation's `forall`. The name is what the user wrote and is
    /// used only for printing; identity is the id.
    Skolem(u32, String),
    /// The i-th quantified variable of a `Scheme`. Never appears outside a scheme body.
    Gen(u32),
    Con(String, Vec<Ty>),
    /// Functions are curried: one argument, one result.
    Fun(Box<Ty>, Box<Ty>),
}

impl Ty {
    pub fn con(name: &str) -> Ty {
        Ty::Con(name.to_string(), vec![])
    }

    pub fn app(name: &str, args: Vec<Ty>) -> Ty {
        Ty::Con(name.to_string(), args)
    }

    pub fn fun(arg: Ty, res: Ty) -> Ty {
        Ty::Fun(Box::new(arg), Box::new(res))
    }

    /// `(-> a b c)` as `a -> (b -> c)`. With no arguments this is just `res`.
    pub fn fun_n(args: Vec<Ty>, res: Ty) -> Ty {
        args.into_iter().rev().fold(res, |acc, a| Ty::fun(a, acc))
    }

    pub fn int() -> Ty {
        Ty::con("Int")
    }

    pub fn float() -> Ty {
        Ty::con("Float")
    }

    pub fn bool() -> Ty {
        Ty::con("Bool")
    }

    pub fn char() -> Ty {
        Ty::con("Char")
    }

    pub fn string() -> Ty {
        Ty::con("String")
    }

    pub fn unit() -> Ty {
        Ty::con("Unit")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemeVar {
    /// Name used when printing the scheme.
    pub name: String,
    /// Instantiations of this variable must be first-order types.
    pub first_order: bool,
    /// Instantiations must be sendable: no Ref or Array anywhere in them (spec §4.2).
    pub sendable: bool,
}

/// A type quantified over `vars`; the body refers to them as `Gen(i)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scheme {
    pub vars: Vec<SchemeVar>,
    pub ty: Ty,
}

impl Scheme {
    pub fn mono(ty: Ty) -> Scheme {
        Scheme { vars: vec![], ty }
    }
}

/// Printable names for generated type variables: a..z, then a1..z1, a2...
pub fn letter_name(i: usize) -> String {
    let c = (b'a' + (i % 26) as u8) as char;
    if i < 26 {
        c.to_string()
    } else {
        format!("{c}{}", i / 26)
    }
}

/// Replaces `Gen(i)` with `args[i]`.
pub fn subst_gen(t: &Ty, args: &[Ty]) -> Ty {
    match t {
        Ty::Gen(i) => args[*i as usize].clone(),
        Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| subst_gen(x, args)).collect()),
        Ty::Fun(a, r) => Ty::fun(subst_gen(a, args), subst_gen(r, args)),
        Ty::Var(_) | Ty::Skolem(..) => t.clone(),
    }
}

#[derive(Debug, Clone)]
pub(crate) struct VarSlot {
    /// Shared, so that `Tvs::head` can hand it out without copying or borrowing the store. (`Rc`
    /// makes `Tvs` single-threaded; switch to `Arc` if a store must cross threads.)
    pub(crate) binding: Option<Rc<Ty>>,
    /// Let-nesting level at which the variable was created (lowered by unification).
    pub(crate) level: u32,
    pub(crate) first_order: bool,
    /// `Some(origin)` when the type must be sendable; `origin` names the binding that requires
    /// it, for messages (empty when unknown).
    pub(crate) sendable: Option<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct SkolemSlot {
    pub(crate) first_order: bool,
    /// `Some(origin)` when the type must be sendable; `origin` names the binding that requires
    /// it, for messages (empty when unknown).
    pub(crate) sendable: Option<String>,
    /// Whether the first-order flag may be set. True for annotation skolems, whose flag flows into
    /// the definition's scheme; false for skolems introduced by patterns, which stand for a type
    /// chosen elsewhere and so can never be required to be first-order.
    pub(crate) flaggable: bool,
    /// Let-level of the scope that introduced the skolem. A variable of a shallower level may not
    /// be bound to a type containing it (the escape check).
    pub(crate) level: u32,
    /// A local type equation (from a GADT match arm) currently in force.
    pub(crate) binding: Option<Rc<Ty>>,
}

/// Owns every unification variable and skolem of one checking session.
#[derive(Debug, Clone, Default)]
pub struct Tvs {
    pub(crate) vars: Vec<VarSlot>,
    pub(crate) skolems: Vec<SkolemSlot>,
    /// Skolems bound by local equations, in binding order; undone by `restore_local`.
    pub(crate) eq_log: Vec<u32>,
    /// Pattern skolems made first-order by an equation on a first-order skolem, in order; the
    /// flag is a fact only while the equation holds, so `restore_local` clears it again.
    pub(crate) forced_log: Vec<u32>,
    /// While set, unbound variables of a lower level may not be bound (a GADT refinement is in force).
    pub(crate) floor: Option<u32>,
    /// Inside `unify_refining`: unbound skolems may be bound, as local equations.
    pub(crate) refining: bool,
}

/// Refinement state saved when a match arm starts and restored when it ends.
#[derive(Debug, Clone, Copy)]
pub struct LocalMark {
    log: usize,
    forced: usize,
    floor: Option<u32>,
}

impl Tvs {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh(&mut self, level: u32) -> Ty {
        self.fresh_with(level, false)
    }

    pub fn fresh_with(&mut self, level: u32, first_order: bool) -> Ty {
        let id = TvId(self.vars.len() as u32);
        self.vars.push(VarSlot {
            binding: None,
            level,
            first_order,
            sendable: None,
        });
        Ty::Var(id)
    }

    /// A skolem for an annotation's type variable (level 0: it can never escape). It may be
    /// flagged first-order; the flag flows into the definition's scheme.
    pub fn fresh_skolem(&mut self, name: &str) -> Ty {
        self.push_skolem(name, 0, true)
    }

    /// A skolem introduced at `level` by a pattern, e.g. an existential type unpacked by a match
    /// arm. It is never first-order (unless an equation binds it to a first-order type).
    pub fn fresh_skolem_at(&mut self, name: &str, level: u32) -> Ty {
        self.push_skolem(name, level, false)
    }

    fn push_skolem(&mut self, name: &str, level: u32, flaggable: bool) -> Ty {
        let id = self.skolems.len() as u32;
        self.skolems.push(SkolemSlot {
            first_order: false,
            sendable: None,
            flaggable,
            level,
            binding: None,
        });
        Ty::Skolem(id, name.to_string())
    }

    pub fn skolem_level(&self, id: u32) -> u32 {
        self.skolems[id as usize].level
    }

    pub fn level(&self, v: TvId) -> u32 {
        self.vars[v.0 as usize].level
    }

    pub fn var_first_order(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].first_order
    }

    pub fn skolem_first_order(&self, id: u32) -> bool {
        self.skolems[id as usize].first_order
    }

    /// Follows variable bindings and local skolem equations at the top of `t` only.
    pub fn resolve(&self, t: &Ty) -> Ty {
        (*self.head(t)).clone()
    }

    /// `resolve` without copying: the head is `t` itself or a binding, shared. It does not borrow
    /// the store, so the caller may mutate it while walking the head's children.
    pub(crate) fn head<'a>(&self, t: &'a Ty) -> Head<'a> {
        let mut cur = Head::Here(t);
        loop {
            let next = match &*cur {
                Ty::Var(v) => self.vars[v.0 as usize].binding.clone(),
                Ty::Skolem(id, _) => self.skolems[*id as usize].binding.clone(),
                _ => None,
            };
            match next {
                Some(b) => cur = Head::Bound(b),
                None => return cur,
            }
        }
    }

    pub fn local_mark(&self) -> LocalMark {
        LocalMark {
            log: self.eq_log.len(),
            forced: self.forced_log.len(),
            floor: self.floor,
        }
    }

    /// Undoes the local equations added since `m`, and restores the floor.
    pub fn restore_local(&mut self, m: LocalMark) {
        while self.eq_log.len() > m.log {
            let id = self.eq_log.pop().expect("the log is longer than the mark");
            self.skolems[id as usize].binding = None;
        }
        while self.forced_log.len() > m.forced {
            let id = self
                .forced_log
                .pop()
                .expect("the log is longer than the mark");
            self.skolems[id as usize].first_order = false;
        }
        self.floor = m.floor;
    }

    /// Substitutes all bound variables, recursively.
    pub fn zonk(&self, t: &Ty) -> Ty {
        match &*self.head(t) {
            Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| self.zonk(x)).collect()),
            Ty::Fun(a, r) => Ty::fun(self.zonk(a), self.zonk(r)),
            other => other.clone(),
        }
    }

    pub fn var_sendable(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].sendable.is_some()
    }

    pub fn skolem_sendable(&self, id: u32) -> bool {
        self.skolems[id as usize].sendable.is_some()
    }

    /// Instantiates a scheme with fresh variables at `level`. Also returns the instantiation, one
    /// type per scheme variable; typed Core records it.
    pub fn instantiate(&mut self, s: &Scheme, level: u32) -> (Ty, Vec<Ty>) {
        self.instantiate_from(s, level, "")
    }

    /// `instantiate`, recording `origin` (the binding's name) on the variables that must be
    /// sendable, so that a violation can name it.
    pub fn instantiate_from(&mut self, s: &Scheme, level: u32, origin: &str) -> (Ty, Vec<Ty>) {
        let inst: Vec<Ty> = s
            .vars
            .iter()
            .map(|v| {
                let t = self.fresh_with(level, v.first_order);
                if v.sendable
                    && let Ty::Var(id) = &t
                {
                    self.vars[id.0 as usize].sendable = Some(origin.to_string());
                }
                t
            })
            .collect();
        (subst_gen(&s.ty, &inst), inst)
    }

    /// Unbound variables of `t`, in order of first occurrence.
    pub fn free_vars(&self, t: &Ty, out: &mut Vec<TvId>) {
        match &*self.head(t) {
            Ty::Var(v) => {
                if !out.contains(v) {
                    out.push(*v);
                }
            }
            Ty::Con(_, xs) => {
                for x in xs {
                    self.free_vars(x, out);
                }
            }
            Ty::Fun(a, r) => {
                self.free_vars(a, out);
                self.free_vars(r, out);
            }
            Ty::Skolem(..) => {}
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Unbound variables of `t` created deeper than `level`, in order of first occurrence.
    pub fn quantifiable(&self, t: &Ty, level: u32) -> Vec<TvId> {
        let mut fv = Vec::new();
        self.free_vars(t, &mut fv);
        fv.into_iter().filter(|v| self.level(*v) > level).collect()
    }

    /// Quantifies exactly `vars` (named a, b, ... in order, keeping their first-order flags).
    pub fn close_over(&self, t: &Ty, vars: &[TvId]) -> Scheme {
        let t = self.zonk(t);
        let scheme_vars = vars
            .iter()
            .enumerate()
            .map(|(i, v)| SchemeVar {
                name: letter_name(i),
                first_order: self.var_first_order(*v),
                sendable: self.var_sendable(*v),
            })
            .collect();
        Scheme {
            vars: scheme_vars,
            ty: replace_vars(&t, vars),
        }
    }

    /// Quantifies the unbound variables of `t` created deeper than `level`.
    pub fn generalize(&self, t: &Ty, level: u32) -> Scheme {
        let q = self.quantifiable(t, level);
        self.close_over(t, &q)
    }
}

/// Replaces each variable in `quantified` with `Gen(its index)`. `t` must already be zonked.
fn replace_vars(t: &Ty, quantified: &[TvId]) -> Ty {
    match t {
        Ty::Var(v) => match quantified.iter().position(|q| q == v) {
            Some(i) => Ty::Gen(i as u32),
            None => t.clone(),
        },
        Ty::Con(n, xs) => Ty::Con(
            n.clone(),
            xs.iter().map(|x| replace_vars(x, quantified)).collect(),
        ),
        Ty::Fun(a, r) => Ty::fun(replace_vars(a, quantified), replace_vars(r, quantified)),
        Ty::Skolem(..) | Ty::Gen(_) => t.clone(),
    }
}

/// The head of a type after following bindings: see `Tvs::head`.
pub(crate) enum Head<'a> {
    /// The type passed in, which was not bound.
    Here(&'a Ty),
    /// A binding it led to.
    Bound(Rc<Ty>),
}

impl Deref for Head<'_> {
    type Target = Ty;

    fn deref(&self) -> &Ty {
        match self {
            Head::Here(t) => t,
            Head::Bound(t) => t,
        }
    }
}
