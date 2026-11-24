//! The hashed IR → Low IR: top-level functions and CAFs, ANF with join points, known calls and
//! curry wrappers, and closure conversion. `matchc` compiles `match`.

use std::collections::HashMap;

use alang_store::{HCore, HDef, Hash, TermRef, TyRef};
use alang_syntax::Lit;

use crate::LowerError;
use crate::builder::FnBuilder;
use crate::collect::{Collected, Source, collect};
use crate::ctors::Ctors;
use crate::free::free_vars;
use crate::ir::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowerOptions {
    /// Whether `quote` may be lowered (false when building a native binary).
    pub allow_quote: bool,
}

/// Lowers `entry` (an expression converted by `EvalContext::convert`) and everything it reaches.
/// The program's entry function takes no arguments and returns the expression's value.
pub fn lower(src: &dyn Source, entry: &HDef) -> Result<Program, LowerError> {
    let collected = collect(src, entry).map_err(LowerError::Source)?;
    lower_collected(&collected, entry, LowerOptions { allow_quote: true })
}

/// Lowers an already collected (and, for staging, expanded) program.
pub fn lower_collected(
    collected: &Collected,
    entry: &HDef,
    opts: LowerOptions,
) -> Result<Program, LowerError> {
    let mut l = Lowerer::new(collected, opts);
    l.declare();
    l.define_all()?;
    let cx = DefCtx {
        group: None,
        origin: None,
        name: "expr".into(),
    };
    let f = l.body_fun(&cx, &entry.body)?;
    let id = l.reserve();
    l.funs[id as usize] = Some(f);
    let mut p = l.finish(id)?;
    crate::rc::insert(&mut p);
    Ok(p)
}

#[derive(Clone, Copy)]
enum Known {
    Fun { id: FunId, arity: usize },
    Caf(GlobalId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Callee {
    Fun(FunId),
    Prim(Prim),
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
}

pub(crate) struct Lowerer<'a> {
    c: &'a Collected,
    opts: LowerOptions,
    /// What quoted code names, without duplicates.
    code_refs: Vec<CodeRef>,
    pub(crate) ctors: Ctors,
    funs: Vec<Option<Fun>>,
    globals: Vec<Global>,
    known: HashMap<(Hash, u32), Known>,
    /// Name, origin and arity of every known function (their bodies may not exist yet).
    sigs: HashMap<FunId, Sig>,
    wrappers: HashMap<(Callee, usize), FunId>,
    lambdas: u32,
}

/// A known function's name, origin and arity.
type Sig = (String, Option<(Hash, u32)>, usize);

/// The number of leading lambdas: a top-level definition's arity.
fn lambdas(mut e: &HCore) -> usize {
    let mut n = 0;
    while let HCore::Lam { body, .. } = e {
        n += 1;
        e = body;
    }
    n
}

fn lookup(scope: &[Var], index: u32) -> Result<Var, LowerError> {
    scope
        .len()
        .checked_sub(1 + index as usize)
        .map(|p| scope[p])
        .filter(|v| *v != Var::MAX)
        .ok_or_else(|| LowerError::Internal(format!("unbound variable {index}")))
}

pub(crate) fn constant(l: &Lit) -> Const {
    match l {
        Lit::Int(n) => Const::Int(*n),
        Lit::Float(x) => Const::Float(*x),
        Lit::Str(s) => Const::Str(s.clone()),
        Lit::Char(c) => Const::Char(*c),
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
            let arity = lambdas(&m.def.body);
            let k = if arity > 0 {
                let id = self.reserve();
                self.sigs
                    .insert(id, (m.name.clone(), Some((*h, *i)), arity));
                Known::Fun { id, arity }
            } else {
                let init = self.reserve();
                self.globals.push(Global {
                    name: m.name.clone(),
                    init,
                });
                Known::Caf((self.globals.len() - 1) as GlobalId)
            };
            self.known.insert((*h, *i), k);
        }
    }

    fn define_all(&mut self) -> Result<(), LowerError> {
        let c = self.c;
        for ((h, i), m) in &c.terms {
            let cx = DefCtx {
                group: Some(*h),
                origin: Some((*h, *i)),
                name: m.name.clone(),
            };
            match self.known[&(*h, *i)] {
                Known::Fun { id, arity } => {
                    let mut fb = FnBuilder::new(&m.name, &cx.name, cx.origin);
                    let mut scope = Vec::new();
                    let mut body = &m.def.body;
                    for _ in 0..arity {
                        let HCore::Lam { body: b, .. } = body else {
                            return Err(LowerError::Internal("arity miscounted".into()));
                        };
                        scope.push(fb.param());
                        body = b;
                    }
                    self.expr(&mut fb, &cx, &mut scope, body, Cont::Tail)?;
                    self.funs[id as usize] = Some(fb.finish()?);
                }
                Known::Caf(g) => {
                    let init = self.globals[g as usize].init;
                    let f = self.body_fun(&cx, &m.def.body)?;
                    self.funs[init as usize] = Some(f);
                }
            }
        }
        Ok(())
    }

    /// A function without parameters that returns `body`'s value.
    fn body_fun(&mut self, cx: &DefCtx, body: &HCore) -> Result<Fun, LowerError> {
        let mut fb = FnBuilder::new(&cx.name, &cx.name, cx.origin);
        self.expr(&mut fb, cx, &mut Vec::new(), body, Cont::Tail)?;
        fb.finish()
    }

    fn finish(self, entry: FunId) -> Result<Program, LowerError> {
        let funs = self
            .funs
            .into_iter()
            .enumerate()
            .map(|(i, f)| {
                f.ok_or_else(|| LowerError::Internal(format!("function {i} was never defined")))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let prelude = self.ctors.prelude.clone();
        Ok(Program {
            ctors: self.ctors.infos,
            prelude,
            funs,
            globals: self.globals,
            code_refs: self.code_refs,
            entry,
        })
    }

    pub(crate) fn value(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Var>,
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
        scope: &mut Vec<Var>,
        es: &[&HCore],
    ) -> Result<Vec<Var>, LowerError> {
        es.iter().map(|e| self.value(fb, cx, scope, e)).collect()
    }

    /// Lowers `e`, delivering its value to `cont`. Returns `Some` only for `Cont::Value`.
    pub(crate) fn expr(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Var>,
        e: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        match e {
            HCore::Lit(l) => {
                let v = fb.emit(Op::Const(constant(l)));
                Ok(deliver(fb, v, cont))
            }
            HCore::Var { index, .. } => {
                let v = lookup(scope, *index)?;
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
            HCore::App(..) | HCore::Ref { .. } | HCore::Builtin { .. } => {
                self.app(fb, cx, scope, e, cont)
            }
            HCore::Lam { .. } => {
                let v = self.closure(fb, cx, scope, e)?;
                Ok(deliver(fb, v, cont))
            }
            HCore::Let { value, body, .. } => {
                let v = self.value(fb, cx, scope, value)?;
                scope.push(v);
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
            HCore::Match { scrut, arms, .. } => self.match_expr(fb, cx, scope, scrut, arms, cont),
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

    pub(crate) fn lookup_var(&self, scope: &[Var], index: u32) -> Result<Var, LowerError> {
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
        let name = self
            .c
            .terms
            .get(&def)
            .ok_or_else(|| {
                LowerError::Internal(format!(
                    "definition {}/{} was not collected",
                    def.0.short(),
                    def.1
                ))
            })?
            .name
            .clone();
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

    fn known_of(&self, cx: &DefCtx, t: &TermRef) -> Result<Known, LowerError> {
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
        scope: &mut Vec<Var>,
        e: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        let mut args: Vec<&HCore> = Vec::new();
        let mut head = e;
        while let HCore::App(f, a) = head {
            args.push(a);
            head = f;
        }
        args.reverse();
        let (callee, arity, head_value) = match head {
            HCore::Ref { target, .. } => match self.known_of(cx, target)? {
                Known::Fun { id, arity } => (Some(Callee::Fun(id)), arity, None),
                Known::Caf(g) => (None, 0, Some(fb.emit(Op::Global(g)))),
            },
            HCore::Builtin { name, .. } => {
                let p = Prim::of(name)
                    .ok_or_else(|| LowerError::Internal(format!("unknown builtin `{name}`")))?;
                (Some(Callee::Prim(p)), p.arity(), None)
            }
            _ => (None, 0, Some(self.value(fb, cx, scope, head)?)),
        };
        let mut rest: &[&HCore] = &args;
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
                    Callee::Prim(p) => fb.emit(Op::Prim {
                        prim: p,
                        args: vals,
                    }),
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
            Callee::Prim(p) => (p.name().to_string(), String::new(), None, p.arity()),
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
                Callee::Prim(p) => {
                    let v = fb.emit(Op::Prim { prim: p, args });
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

    /// Closure conversion. A lambda becomes a function of (closure, argument) whose captured
    /// variables are the lambda's free variables, in increasing de Bruijn order.
    fn closure(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &[Var],
        lam: &HCore,
    ) -> Result<Var, LowerError> {
        let HCore::Lam { body, .. } = lam else {
            return Err(LowerError::Internal("closure of a non-lambda".into()));
        };
        let free = free_vars(lam);
        let captured: Vec<Var> = free
            .iter()
            .map(|i| lookup(scope, *i))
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
        // A scope in which each captured index resolves to the closure field holding it.
        let depth = free.iter().next_back().map_or(0, |m| *m as usize + 1);
        let mut iscope = vec![Var::MAX; depth];
        for (j, i) in free.iter().enumerate() {
            iscope[depth - 1 - *i as usize] = inner.emit(Op::Field {
                obj: env,
                index: j as u32,
            });
        }
        iscope.push(x);
        self.expr(&mut inner, cx, &mut iscope, body, Cont::Tail)?;
        self.funs[id as usize] = Some(inner.finish()?);
        Ok(fb.emit(Op::MakeClosure { fun: id, captured }))
    }
}
