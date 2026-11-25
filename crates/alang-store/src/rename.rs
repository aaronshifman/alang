//! Renaming references in stored source, so that re-checks keep resolving after a rename.

use alang_syntax::{
    Arm, AssumeDecl, CtorDecl, DataDecl, DefDecl, Expr, Form, LawDecl, Pattern, PropDecl,
    RefinesDecl, SpecDecl, TopLevel, Type,
};

use crate::db::Kind;

/// Renames the definition `old` to `new` wherever `form` refers to it (respecting local
/// shadowing), including `form`'s own name. Returns `None` if a local binder would capture `new`.
pub(crate) fn rename_term(form: &TopLevel, old: &str, new: &str) -> Option<TopLevel> {
    match form {
        TopLevel::Data(_) => Some(form.clone()),
        TopLevel::Def(d) => {
            let mut captured = false;
            let body = var_expr(&d.body, old, new, &mut Vec::new(), &mut captured);
            (!captured).then(|| {
                TopLevel::Def(DefDecl {
                    name: if d.name == old {
                        new.to_string()
                    } else {
                        d.name.clone()
                    },
                    ann: d.ann.clone(),
                    body,
                })
            })
        }
    }
}

fn var_expr(e: &Expr, old: &str, new: &str, bound: &mut Vec<String>, captured: &mut bool) -> Expr {
    let mut go = |e: &Expr, bound: &mut Vec<String>| var_expr(e, old, new, bound, captured);
    match e {
        Expr::Var(n) if n == old && !bound.iter().any(|b| b == old) => {
            if bound.iter().any(|b| b == new) {
                *captured = true;
            }
            Expr::Var(new.to_string())
        }
        Expr::Lit(_) | Expr::Var(_) => e.clone(),
        Expr::Ctor(c, args) => Expr::Ctor(c.clone(), args.iter().map(|a| go(a, bound)).collect()),
        Expr::App(f, args) => {
            let f = go(f, bound);
            Expr::App(Box::new(f), args.iter().map(|a| go(a, bound)).collect())
        }
        Expr::Fn(ps, b) => {
            let mark = bound.len();
            bound.extend(ps.iter().cloned());
            let b = go(b, bound);
            bound.truncate(mark);
            Expr::Fn(ps.clone(), Box::new(b))
        }
        Expr::Let(binds, b) => {
            let mark = bound.len();
            let mut out = Vec::new();
            for (n, v) in binds {
                out.push((n.clone(), go(v, bound)));
                bound.push(n.clone());
            }
            let b = go(b, bound);
            bound.truncate(mark);
            Expr::Let(out, Box::new(b))
        }
        Expr::If(a, b, c) => {
            let a = go(a, bound);
            let b = go(b, bound);
            let c = go(c, bound);
            Expr::If(Box::new(a), Box::new(b), Box::new(c))
        }
        Expr::Match(s, arms) => {
            let s = go(s, bound);
            let arms = arms
                .iter()
                .map(|arm| {
                    let mark = bound.len();
                    pattern_vars(&arm.pat, bound);
                    let rhs = go(&arm.rhs, bound);
                    bound.truncate(mark);
                    Arm {
                        pat: arm.pat.clone(),
                        rhs,
                    }
                })
                .collect();
            Expr::Match(Box::new(s), arms)
        }
        Expr::The(t, x) => Expr::The(t.clone(), Box::new(go(x, bound))),
        Expr::Quote(x) => Expr::Quote(Box::new(go(x, bound))),
        Expr::Splice(x) => Expr::Splice(Box::new(go(x, bound))),
    }
}

fn pattern_vars(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Var(n) => out.push(n.clone()),
        Pattern::Ctor(_, ps) => ps.iter().for_each(|p| pattern_vars(p, out)),
        Pattern::Wild | Pattern::Lit(_) => {}
    }
}

/// Renames the data type `old` to `new` wherever `form` mentions it, including `form`'s own name.
/// Type names cannot be captured (type variables are lowercase).
pub(crate) fn rename_type(form: &TopLevel, old: &str, new: &str) -> TopLevel {
    match form {
        TopLevel::Data(d) => TopLevel::Data(DataDecl {
            name: if d.name == old {
                new.to_string()
            } else {
                d.name.clone()
            },
            params: d.params.clone(),
            ctors: d
                .ctors
                .iter()
                .map(|c| match c {
                    CtorDecl::Plain { name, fields } => CtorDecl::Plain {
                        name: name.clone(),
                        fields: fields.iter().map(|t| ty(t, old, new)).collect(),
                    },
                    CtorDecl::Gadt { name, sig } => CtorDecl::Gadt {
                        name: name.clone(),
                        sig: ty(sig, old, new),
                    },
                })
                .collect(),
        }),
        TopLevel::Def(d) => TopLevel::Def(DefDecl {
            name: d.name.clone(),
            ann: d.ann.as_ref().map(|t| ty(t, old, new)),
            body: type_expr(&d.body, old, new),
        }),
    }
}

fn ty(t: &Type, old: &str, new: &str) -> Type {
    match t {
        Type::Var(_) => t.clone(),
        Type::Con(n, args) => Type::Con(
            if n == old { new.to_string() } else { n.clone() },
            args.iter().map(|a| ty(a, old, new)).collect(),
        ),
        Type::Fun(args, r) => Type::Fun(
            args.iter().map(|a| ty(a, old, new)).collect(),
            Box::new(ty(r, old, new)),
        ),
        Type::Forall(vs, b) => Type::Forall(vs.clone(), Box::new(ty(b, old, new))),
        Type::Eff(r, b) => Type::Eff(r.clone(), Box::new(ty(b, old, new))),
    }
}

fn type_expr(e: &Expr, old: &str, new: &str) -> Expr {
    let go = |e: &Expr| type_expr(e, old, new);
    match e {
        Expr::Lit(_) | Expr::Var(_) => e.clone(),
        Expr::Ctor(c, args) => Expr::Ctor(c.clone(), args.iter().map(go).collect()),
        Expr::App(f, args) => Expr::App(Box::new(go(f)), args.iter().map(go).collect()),
        Expr::Fn(ps, b) => Expr::Fn(ps.clone(), Box::new(go(b))),
        Expr::Let(binds, b) => Expr::Let(
            binds.iter().map(|(n, v)| (n.clone(), go(v))).collect(),
            Box::new(go(b)),
        ),
        Expr::If(a, b, c) => Expr::If(Box::new(go(a)), Box::new(go(b)), Box::new(go(c))),
        Expr::Match(s, arms) => Expr::Match(
            Box::new(go(s)),
            arms.iter()
                .map(|a| Arm {
                    pat: a.pat.clone(),
                    rhs: go(&a.rhs),
                })
                .collect(),
        ),
        Expr::The(t, x) => Expr::The(Box::new(ty(t, old, new)), Box::new(go(x))),
        Expr::Quote(x) => Expr::Quote(Box::new(go(x))),
        Expr::Splice(x) => Expr::Splice(Box::new(go(x))),
    }
}

/// Renames the definition (`kind` Term) or data type (`kind` Data) `old` to `new` in a spec or
/// law. In a spec, the specified name is bound (it is the implementation under test): renaming
/// the spec's own definition renames it there too, and renaming another definition to it is a
/// capture. Returns `None` on a capture.
pub(crate) fn rename_in_prop(form: &Form, kind: Kind, old: &str, new: &str) -> Option<Form> {
    match (form, kind) {
        (Form::Top(_), _) => Some(form.clone()),
        (Form::Law(l), Kind::Data) => Some(Form::Law(LawDecl {
            name: l.name.clone(),
            body: type_expr(&l.body, old, new),
        })),
        (Form::Spec(s), Kind::Data) => Some(Form::Spec(SpecDecl {
            name: s.name.clone(),
            ty: ty(&s.ty, old, new),
            props: s
                .props
                .iter()
                .map(|p| PropDecl {
                    name: p.name.clone(),
                    body: type_expr(&p.body, old, new),
                })
                .collect(),
        })),
        // A refines names only terms: a type rename leaves it alone, and nothing can capture.
        (Form::Refines(_) | Form::AssumeTotal(_), Kind::Data) => Some(form.clone()),
        // An assumption names only its term, which nothing can capture.
        (Form::AssumeTotal(a), _) => Some(Form::AssumeTotal(AssumeDecl {
            name: if a.name == old {
                new.to_string()
            } else {
                a.name.clone()
            },
        })),
        (Form::Refines(r), _) => {
            let sw = |n: &String| if n == old { new.to_string() } else { n.clone() };
            Some(Form::Refines(RefinesDecl {
                name: r.name.clone(),
                imp: sw(&r.imp),
                model: sw(&r.model),
                via: r.via.as_ref().map(sw),
                when: r.when.as_ref().map(sw),
            }))
        }
        (Form::Law(l), _) => {
            let mut captured = false;
            let body = var_expr(&l.body, old, new, &mut Vec::new(), &mut captured);
            (!captured).then(|| {
                Form::Law(LawDecl {
                    name: l.name.clone(),
                    body,
                })
            })
        }
        (Form::Spec(s), _) => {
            let own = s.name == old;
            let mut captured = false;
            let props = s
                .props
                .iter()
                .map(|p| {
                    let mut bound = if own {
                        Vec::new()
                    } else {
                        vec![s.name.clone()]
                    };
                    PropDecl {
                        name: p.name.clone(),
                        body: var_expr(&p.body, old, new, &mut bound, &mut captured),
                    }
                })
                .collect();
            (!captured).then(|| {
                Form::Spec(SpecDecl {
                    name: if own { new.to_string() } else { s.name.clone() },
                    ty: s.ty.clone(),
                    props,
                })
            })
        }
    }
}
