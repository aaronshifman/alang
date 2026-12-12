//! Code values: quoted code built at runtime (Plan 6 spec, "6b design").

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use alang_lower::{CodeRef, Program};
use alang_syntax::{Arm, Expr, Lit, MAX_DEPTH, Pattern};

use crate::budget::{Budget, Fault};

/// A code node and the depth of the tree under it. Every recursive walk over code (printing,
/// dropping, and the checker and lowering of spliced code) is bounded by that depth, which
/// `Code::new` keeps within the reader's nesting limit, exactly as for parsed source.
#[derive(Debug, Clone, PartialEq)]
pub struct Code {
    pub term: CodeTerm,
    depth: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CodeTerm {
    Var(i64),
    Lit(Lit),
    /// `Program::code_refs` index.
    Ref(u32),
    Builtin(String),
    Ctor(u32, Vec<Arc<Code>>),
    App(Arc<Code>, Arc<Code>),
    Lam(i64, Arc<Code>),
    Let(i64, Arc<Code>, Arc<Code>),
    If(Arc<Code>, Arc<Code>, Arc<Code>),
    Match(Arc<Code>, Vec<(Arc<Code>, Arc<Code>)>),
    PWild,
    PBind(i64),
    PLit(Lit),
    PCtor(u32, Vec<Arc<Code>>),
}

impl Code {
    /// A node over `term`, or `eval.code_too_deep` if it would nest deeper than `MAX_DEPTH`.
    pub fn new(term: CodeTerm) -> Result<Code, Fault> {
        let below = match &term {
            CodeTerm::Var(_)
            | CodeTerm::Lit(_)
            | CodeTerm::Ref(_)
            | CodeTerm::Builtin(_)
            | CodeTerm::PWild
            | CodeTerm::PBind(_)
            | CodeTerm::PLit(_) => 0,
            CodeTerm::Ctor(_, xs) | CodeTerm::PCtor(_, xs) => {
                xs.iter().map(|x| x.depth).max().unwrap_or(0)
            }
            CodeTerm::App(a, b) => a.depth.max(b.depth),
            CodeTerm::Lam(_, b) => b.depth,
            CodeTerm::Let(_, a, b) => a.depth.max(b.depth),
            CodeTerm::If(a, b, c) => a.depth.max(b.depth).max(c.depth),
            CodeTerm::Match(s, arms) => arms
                .iter()
                .map(|(p, b)| p.depth.max(b.depth))
                .fold(s.depth, u32::max),
        };
        let depth = below + 1;
        if depth as usize > MAX_DEPTH {
            return Err(Fault::new(
                "eval.code_too_deep",
                format!("the code being built nests deeper than {MAX_DEPTH} levels"),
            ));
        }
        Ok(Code { term, depth })
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }
}

/// Converts code to surface syntax. Binders are named `v%1`, `v%2`, … in order of appearance
/// (prefixed with more `%` if a referenced name would collide), so alpha-equivalent code prints
/// the same; a variable outside its binder's scope prints as `v%freeN`. Curried applications,
/// lambdas and lets print in their multi-argument forms. Every node visited costs one budget
/// step: code shares subterms, so its printed size can be exponential in the work that built it.
pub fn to_expr(t: &Code, prog: &Program, budget: &mut Budget) -> Result<Expr, Fault> {
    let mut used = HashSet::new();
    collect_names(t, prog, &mut used, budget)?;
    let mut prefix = String::from("v%");
    while used.iter().any(|n| n.starts_with(&prefix)) {
        prefix.push('%');
    }
    Namer {
        prog,
        names: HashMap::new(),
        count: 0,
        prefix,
        budget,
    }
    .expr(t)
}

/// The canonical source of a code value. Costs as `to_expr` does.
pub fn source(t: &Code, prog: &Program, budget: &mut Budget) -> Result<String, Fault> {
    Ok(to_expr(t, prog, budget)?.to_sexpr().to_string())
}

fn ref_name(prog: &Program, k: u32) -> &str {
    match &prog.code_refs[k as usize] {
        CodeRef::Term { name, .. } | CodeRef::Ctor { name, .. } => name,
    }
}

/// Every global, constructor and builtin name the code references.
fn collect_names<'t>(
    t: &'t Code,
    prog: &'t Program,
    out: &mut HashSet<&'t str>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.charge()?;
    match &t.term {
        CodeTerm::Ref(k) => {
            out.insert(ref_name(prog, *k));
        }
        CodeTerm::Builtin(n) => {
            out.insert(n);
        }
        CodeTerm::Ctor(k, xs) | CodeTerm::PCtor(k, xs) => {
            out.insert(ref_name(prog, *k));
            for x in xs {
                collect_names(x, prog, out, budget)?;
            }
        }
        CodeTerm::App(a, b) | CodeTerm::Let(_, a, b) => {
            collect_names(a, prog, out, budget)?;
            collect_names(b, prog, out, budget)?;
        }
        CodeTerm::Lam(_, b) => collect_names(b, prog, out, budget)?,
        CodeTerm::If(c, a, b) => {
            collect_names(c, prog, out, budget)?;
            collect_names(a, prog, out, budget)?;
            collect_names(b, prog, out, budget)?;
        }
        CodeTerm::Match(s, arms) => {
            collect_names(s, prog, out, budget)?;
            for (p, b) in arms {
                collect_names(p, prog, out, budget)?;
                collect_names(b, prog, out, budget)?;
            }
        }
        CodeTerm::Var(_)
        | CodeTerm::Lit(_)
        | CodeTerm::PWild
        | CodeTerm::PBind(_)
        | CodeTerm::PLit(_) => {}
    }
    Ok(())
}

/// Binders in scope, and what each one shadowed (restored when its scope ends).
type Saved = Vec<(i64, Option<String>)>;

struct Namer<'p, 'b> {
    prog: &'p Program,
    names: HashMap<i64, String>,
    count: usize,
    prefix: String,
    budget: &'b mut Budget,
}

impl Namer<'_, '_> {
    /// The next binder name, in order of appearance.
    fn fresh(&mut self) -> String {
        self.count += 1;
        format!("{}{}", self.prefix, self.count)
    }

    /// Brings binder `id` into scope as `n`, until `leave(saved)`.
    fn enter(&mut self, id: i64, n: String, saved: &mut Saved) {
        saved.push((id, self.names.insert(id, n)));
    }

    /// Ends the scopes of `saved`'s binders, innermost first.
    fn leave(&mut self, saved: Saved) {
        for (id, old) in saved.into_iter().rev() {
            match old {
                Some(n) => self.names.insert(id, n),
                None => self.names.remove(&id),
            };
        }
    }

    fn var(&self, id: i64) -> String {
        self.names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}free{id}", self.prefix))
    }

    fn expr(&mut self, t: &Code) -> Result<Expr, Fault> {
        self.budget.charge()?;
        Ok(match &t.term {
            CodeTerm::Var(id) => Expr::Var(self.var(*id)),
            CodeTerm::Lit(l) => Expr::Lit(l.clone()),
            CodeTerm::Ref(k) => Expr::Var(ref_name(self.prog, *k).to_string()),
            CodeTerm::Builtin(n) => Expr::Var(n.clone()),
            CodeTerm::Ctor(k, xs) => Expr::Ctor(
                ref_name(self.prog, *k).to_string(),
                xs.iter().map(|x| self.expr(x)).collect::<Result<_, _>>()?,
            ),
            CodeTerm::App(..) => {
                let mut args = Vec::new();
                let mut f = t;
                while let CodeTerm::App(g, a) = &f.term {
                    if !args.is_empty() {
                        self.budget.charge()?;
                    }
                    args.push(a);
                    f = g;
                }
                let f = self.expr(f)?;
                let args = args
                    .iter()
                    .rev()
                    .map(|a| self.expr(a))
                    .collect::<Result<_, _>>()?;
                Expr::App(Box::new(f), args)
            }
            CodeTerm::Lam(..) => {
                let mut saved = Saved::new();
                let mut params = Vec::new();
                let mut b = t;
                while let CodeTerm::Lam(id, body) = &b.term {
                    if !params.is_empty() {
                        self.budget.charge()?;
                    }
                    let n = self.fresh();
                    self.enter(*id, n.clone(), &mut saved);
                    params.push(n);
                    b = body;
                }
                let body = self.expr(b)?;
                self.leave(saved);
                Expr::Fn(params, Box::new(body))
            }
            CodeTerm::Let(..) => {
                let mut saved = Saved::new();
                let mut binds = Vec::new();
                let mut b = t;
                while let CodeTerm::Let(id, v, body) = &b.term {
                    if !binds.is_empty() {
                        self.budget.charge()?;
                    }
                    // The binder is named first, in textual order, but `v` cannot see it.
                    let n = self.fresh();
                    let v = self.expr(v)?;
                    self.enter(*id, n.clone(), &mut saved);
                    binds.push((n, v));
                    b = body;
                }
                let body = self.expr(b)?;
                self.leave(saved);
                Expr::Let(binds, Box::new(body))
            }
            CodeTerm::If(c, a, b) => Expr::If(
                Box::new(self.expr(c)?),
                Box::new(self.expr(a)?),
                Box::new(self.expr(b)?),
            ),
            CodeTerm::Match(s, arms) => {
                let s = self.expr(s)?;
                let mut out = Vec::new();
                for (p, b) in arms {
                    let mut saved = Saved::new();
                    let pat = self.pat(p, &mut saved)?;
                    let rhs = self.expr(b)?;
                    self.leave(saved);
                    out.push(Arm { pat, rhs });
                }
                Expr::Match(Box::new(s), out)
            }
            CodeTerm::PWild | CodeTerm::PBind(_) | CodeTerm::PLit(_) | CodeTerm::PCtor(..) => {
                return Err(Fault::internal("a pattern outside a match arm"));
            }
        })
    }

    fn pat(&mut self, p: &Code, saved: &mut Saved) -> Result<Pattern, Fault> {
        self.budget.charge()?;
        Ok(match &p.term {
            CodeTerm::PWild => Pattern::Wild,
            CodeTerm::PBind(id) => {
                let n = self.fresh();
                self.enter(*id, n.clone(), saved);
                Pattern::Var(n)
            }
            CodeTerm::PLit(l) => Pattern::Lit(l.clone()),
            CodeTerm::PCtor(k, xs) => Pattern::Ctor(
                ref_name(self.prog, *k).to_string(),
                xs.iter()
                    .map(|x| self.pat(x, saved))
                    .collect::<Result<_, _>>()?,
            ),
            other => return Err(Fault::internal(format!("not a pattern: {other:?}"))),
        })
    }
}
