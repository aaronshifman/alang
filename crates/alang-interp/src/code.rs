//! Code values: quoted code built at runtime (Plan 6 spec, "6b design").

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use alang_lower::{CodeRef, Program};
use alang_syntax::{Arm, Expr, Lit, Pattern};

#[derive(Debug, Clone, PartialEq)]
pub enum CodeTerm {
    Var(i64),
    Lit(Lit),
    /// `Program::code_refs` index.
    Ref(u32),
    Builtin(String),
    Ctor(u32, Vec<Rc<CodeTerm>>),
    App(Rc<CodeTerm>, Rc<CodeTerm>),
    Lam(i64, Rc<CodeTerm>),
    Let(i64, Rc<CodeTerm>, Rc<CodeTerm>),
    If(Rc<CodeTerm>, Rc<CodeTerm>, Rc<CodeTerm>),
    Match(Rc<CodeTerm>, Vec<(Rc<CodeTerm>, Rc<CodeTerm>)>),
    PWild,
    PBind(i64),
    PLit(Lit),
    PCtor(u32, Vec<Rc<CodeTerm>>),
}

/// Converts code to surface syntax. Binders are named `v%1`, `v%2`, … in order of appearance
/// (prefixed with more `%` if a referenced name would collide), so alpha-equivalent code prints
/// the same. Curried applications, lambdas and lets print in their multi-argument forms.
pub fn to_expr(t: &CodeTerm, prog: &Program) -> Expr {
    let mut used = HashSet::new();
    collect_names(t, prog, &mut used);
    let mut prefix = String::from("v%");
    while used.iter().any(|n| n.starts_with(&prefix)) {
        prefix.push('%');
    }
    Namer {
        prog,
        names: HashMap::new(),
        count: 0,
        prefix,
    }
    .expr(t)
}

/// The canonical source of a code value.
pub fn source(t: &CodeTerm, prog: &Program) -> String {
    to_expr(t, prog).to_sexpr().to_string()
}

fn ref_name(prog: &Program, k: u32) -> &str {
    match &prog.code_refs[k as usize] {
        CodeRef::Term { name, .. } | CodeRef::Ctor { name, .. } => name,
    }
}

/// Every global, constructor and builtin name the code references.
fn collect_names(t: &CodeTerm, prog: &Program, out: &mut HashSet<String>) {
    match t {
        CodeTerm::Ref(k) => {
            out.insert(ref_name(prog, *k).to_string());
        }
        CodeTerm::Builtin(n) => {
            out.insert(n.clone());
        }
        CodeTerm::Ctor(k, xs) | CodeTerm::PCtor(k, xs) => {
            out.insert(ref_name(prog, *k).to_string());
            for x in xs {
                collect_names(x, prog, out);
            }
        }
        CodeTerm::App(a, b) => {
            collect_names(a, prog, out);
            collect_names(b, prog, out);
        }
        CodeTerm::Lam(_, b) => collect_names(b, prog, out),
        CodeTerm::Let(_, v, b) => {
            collect_names(v, prog, out);
            collect_names(b, prog, out);
        }
        CodeTerm::If(c, a, b) => {
            collect_names(c, prog, out);
            collect_names(a, prog, out);
            collect_names(b, prog, out);
        }
        CodeTerm::Match(s, arms) => {
            collect_names(s, prog, out);
            for (p, b) in arms {
                collect_names(p, prog, out);
                collect_names(b, prog, out);
            }
        }
        CodeTerm::Var(_)
        | CodeTerm::Lit(_)
        | CodeTerm::PWild
        | CodeTerm::PBind(_)
        | CodeTerm::PLit(_) => {}
    }
}

struct Namer<'p> {
    prog: &'p Program,
    names: HashMap<i64, String>,
    count: usize,
    prefix: String,
}

impl Namer<'_> {
    fn bind(&mut self, id: i64) -> String {
        self.count += 1;
        let n = format!("{}{}", self.prefix, self.count);
        self.names.insert(id, n.clone());
        n
    }

    fn var(&self, id: i64) -> String {
        self.names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}free{id}", self.prefix))
    }

    fn expr(&mut self, t: &CodeTerm) -> Expr {
        match t {
            CodeTerm::Var(id) => Expr::Var(self.var(*id)),
            CodeTerm::Lit(l) => Expr::Lit(l.clone()),
            CodeTerm::Ref(k) => Expr::Var(ref_name(self.prog, *k).to_string()),
            CodeTerm::Builtin(n) => Expr::Var(n.clone()),
            CodeTerm::Ctor(k, xs) => Expr::Ctor(
                ref_name(self.prog, *k).to_string(),
                xs.iter().map(|x| self.expr(x)).collect(),
            ),
            CodeTerm::App(..) => {
                let mut args = Vec::new();
                let mut f = t;
                while let CodeTerm::App(g, a) = f {
                    args.push(a);
                    f = g;
                }
                let f = self.expr(f);
                let args = args.iter().rev().map(|a| self.expr(a)).collect();
                Expr::App(Box::new(f), args)
            }
            CodeTerm::Lam(..) => {
                let mut params = Vec::new();
                let mut b = t;
                while let CodeTerm::Lam(id, body) = b {
                    params.push(self.bind(*id));
                    b = body;
                }
                Expr::Fn(params, Box::new(self.expr(b)))
            }
            CodeTerm::Let(..) => {
                let mut binds = Vec::new();
                let mut b = t;
                while let CodeTerm::Let(id, v, body) = b {
                    // The binder is named first, in textual order; `v` cannot see it.
                    let n = self.bind(*id);
                    binds.push((n, self.expr(v)));
                    b = body;
                }
                Expr::Let(binds, Box::new(self.expr(b)))
            }
            CodeTerm::If(c, a, b) => Expr::If(
                Box::new(self.expr(c)),
                Box::new(self.expr(a)),
                Box::new(self.expr(b)),
            ),
            CodeTerm::Match(s, arms) => {
                let s = self.expr(s);
                let arms = arms
                    .iter()
                    .map(|(p, b)| {
                        let pat = self.pat(p);
                        Arm {
                            pat,
                            rhs: self.expr(b),
                        }
                    })
                    .collect();
                Expr::Match(Box::new(s), arms)
            }
            CodeTerm::PWild | CodeTerm::PBind(_) | CodeTerm::PLit(_) | CodeTerm::PCtor(..) => {
                unreachable!("patterns only appear in match arms")
            }
        }
    }

    fn pat(&mut self, p: &CodeTerm) -> Pattern {
        match p {
            CodeTerm::PWild => Pattern::Wild,
            CodeTerm::PBind(id) => Pattern::Var(self.bind(*id)),
            CodeTerm::PLit(l) => Pattern::Lit(l.clone()),
            CodeTerm::PCtor(k, xs) => Pattern::Ctor(
                ref_name(self.prog, *k).to_string(),
                xs.iter().map(|x| self.pat(x)).collect(),
            ),
            other => unreachable!("not a pattern: {other:?}"),
        }
    }
}
