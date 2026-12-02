//! Renaming references in stored source, so that re-checks keep resolving after a rename.

use alang_syntax::{
    Arm, AssumeDecl, Clause, ConformsDecl, CtorDecl, DataDecl, DefDecl, EffLabel, EffRow,
    EffectDecl, EffectLawDecl, Expr, Form, Handle, LawDecl, LetRec, OpDecl, Pattern, PropDecl,
    RecBind, RefinesDecl, RequiresDecl, RetClause, SpecDecl, TopLevel, Type,
};

use alang_syntax::{AstPath, Diagnostic};

use crate::db::Kind;
use crate::walk::Site;

/// Renames the definition `old` to `new` wherever `form` refers to it (respecting local
/// shadowing), including `form`'s own name. Returns `None` if a local binder would capture `new`.
pub(crate) fn rename_term(form: &TopLevel, old: &str, new: &str) -> Option<TopLevel> {
    match form {
        // An effect's operations are named by the effect, not renamed as definitions.
        TopLevel::Data(_) | TopLevel::Effect(_) => Some(form.clone()),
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
        Expr::Handle(h) => {
            let body = go(&h.body, bound);
            let clauses = h
                .clauses
                .iter()
                .map(|c| {
                    let mark = bound.len();
                    bound.extend(c.params.iter().cloned());
                    bound.push(c.resume.clone());
                    let body = go(&c.body, bound);
                    bound.truncate(mark);
                    Clause { body, ..c.clone() }
                })
                .collect();
            let ret = h.ret.as_ref().map(|r| {
                let mark = bound.len();
                bound.push(r.param.clone());
                let body = go(&r.body, bound);
                bound.truncate(mark);
                RetClause {
                    param: r.param.clone(),
                    body,
                }
            });
            Expr::Handle(Box::new(Handle { body, clauses, ret }))
        }
        // Every member is bound in every value and in the body.
        Expr::LetRec(lr) => {
            let mark = bound.len();
            bound.extend(lr.binds.iter().map(|b| b.name.clone()));
            let binds = lr
                .binds
                .iter()
                .map(|b| RecBind {
                    name: b.name.clone(),
                    ann: b.ann.clone(),
                    value: go(&b.value, bound),
                })
                .collect();
            let body = go(&lr.body, bound);
            bound.truncate(mark);
            Expr::LetRec(Box::new(LetRec { binds, body }))
        }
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
            options: d.options.clone(),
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
        TopLevel::Effect(e) => TopLevel::Effect(EffectDecl {
            name: if e.name == old {
                new.to_string()
            } else {
                e.name.clone()
            },
            params: e.params.clone(),
            ops: e
                .ops
                .iter()
                .map(|o| OpDecl {
                    name: o.name.clone(),
                    sig: ty(&o.sig, old, new),
                })
                .collect(),
            laws: e
                .laws
                .iter()
                .map(|l| LawDecl {
                    name: l.name.clone(),
                    body: type_expr(&l.body, old, new),
                })
                .collect(),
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
        Type::Eff(r, b) => Type::Eff(row(r, old, new), Box::new(ty(b, old, new))),
        Type::Row(r) => Type::Row(row(r, old, new)),
    }
}

/// A row's user effects are type-level names, renamed like data types.
fn row(r: &EffRow, old: &str, new: &str) -> EffRow {
    EffRow {
        labels: r
            .labels
            .iter()
            .map(|l| match l {
                EffLabel::Builtin(_) => l.clone(),
                EffLabel::User(n, args) => EffLabel::User(
                    if n == old { new.to_string() } else { n.clone() },
                    args.iter().map(|a| ty(a, old, new)).collect(),
                ),
            })
            .collect(),
        tail: r.tail.clone(),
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
        Expr::Handle(h) => Expr::Handle(Box::new(Handle {
            body: go(&h.body),
            clauses: h
                .clauses
                .iter()
                .map(|c| Clause {
                    body: go(&c.body),
                    ..c.clone()
                })
                .collect(),
            ret: h.ret.as_ref().map(|r| RetClause {
                param: r.param.clone(),
                body: go(&r.body),
            }),
        })),
        Expr::LetRec(lr) => Expr::LetRec(Box::new(LetRec {
            binds: lr
                .binds
                .iter()
                .map(|b| RecBind {
                    name: b.name.clone(),
                    ann: b.ann.as_ref().map(|t| ty(t, old, new)),
                    value: go(&b.value),
                })
                .collect(),
            body: go(&lr.body),
        })),
    }
}

/// The renaming of the effect `old` to `new`, whose operations move as `ops` (old full name,
/// new full name) say, for `walk`: an effect moved to another namespace takes its operations
/// along, as a namespace move takes constructors. A local that would capture a moved operation
/// is `store.rename_capture` in `binding`.
pub(crate) fn effect_renamer<'a>(
    old: &'a str,
    new: &'a str,
    ops: &'a [(String, String)],
    binding: &'a str,
) -> impl FnMut(Site<'_>, &str, &[String]) -> Result<String, Diagnostic> + 'a {
    move |site, name, locals| {
        Ok(match site {
            Site::Type | Site::DataBinder if name == old => new.to_string(),
            Site::Term | Site::OpBinder(_) => match ops.iter().find(|(o, _)| o == name) {
                Some((_, to)) => {
                    if locals.iter().any(|l| l == to) {
                        return Err(Diagnostic::new(
                            "store.rename_capture",
                            format!(
                                "renaming `{old}` to `{new}` moves `{name}` to `{to}`, which a \
                                 local `{to}` in `{binding}` would capture"
                            ),
                        )
                        .at_path(&AstPath::root(binding))
                        .hint("choose a name that is not used as a local there"));
                    }
                    to.clone()
                }
                None => name.to_string(),
            },
            _ => name.to_string(),
        })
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
            requires: s
                .requires
                .iter()
                .map(|r| RequiresDecl {
                    name: r.name.clone(),
                    body: type_expr(&r.body, old, new),
                })
                .collect(),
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
        (Form::EffectLaw(l), Kind::Data) => Some(Form::EffectLaw(EffectLawDecl {
            effect: if l.effect == old {
                new.to_string()
            } else {
                l.effect.clone()
            },
            law: LawDecl {
                name: l.law.name.clone(),
                body: type_expr(&l.law.body, old, new),
            },
        })),
        // A conforms names its handler (a term) and its effect (a type); nothing can capture.
        (Form::Conforms(c), Kind::Data) => Some(Form::Conforms(ConformsDecl {
            handler: c.handler.clone(),
            effect: if c.effect == old {
                new.to_string()
            } else {
                c.effect.clone()
            },
            law: c.law.clone(),
        })),
        (Form::Conforms(c), _) => Some(Form::Conforms(ConformsDecl {
            handler: if c.handler == old {
                new.to_string()
            } else {
                c.handler.clone()
            },
            effect: c.effect.clone(),
            law: c.law.clone(),
        })),
        (Form::EffectLaw(l), _) => {
            let mut captured = false;
            let body = var_expr(&l.law.body, old, new, &mut Vec::new(), &mut captured);
            (!captured).then(|| {
                Form::EffectLaw(EffectLawDecl {
                    effect: l.effect.clone(),
                    law: LawDecl {
                        name: l.law.name.clone(),
                        body,
                    },
                })
            })
        }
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
            // A requires row has no implementation parameter: the spec's name is not bound in
            // it, so it is renamed as a definition's body is.
            let requires = s
                .requires
                .iter()
                .map(|r| RequiresDecl {
                    name: r.name.clone(),
                    body: var_expr(&r.body, old, new, &mut Vec::new(), &mut captured),
                })
                .collect();
            (!captured).then(|| {
                Form::Spec(SpecDecl {
                    name: if own { new.to_string() } else { s.name.clone() },
                    ty: s.ty.clone(),
                    requires,
                    props,
                })
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::parse_program;

    #[test]
    fn a_clause_keeps_its_operation_while_its_body_is_renamed_and_its_binders_shadow() {
        let form = parse_program(
            "(def f (handle (get) (get (k) (k get)) (put (get k) (k get)) (return (get) get)))",
        )
        .unwrap()
        .remove(0);
        let out = rename_term(&form, "get", "fetch").unwrap();
        assert_eq!(
            out.to_sexpr().to_string(),
            "(def f (handle (fetch) (get (k) (k fetch)) (put (get k) (k get)) (return (get) get)))"
        );
    }

    #[test]
    fn letrec_members_shadow_in_every_value_and_the_body() {
        let form = parse_program("(def d (letrec ((a (fn (x) (b x))) (b (fn (y) (a y)))) (b g)))")
            .unwrap()
            .remove(0);
        // `b` is bound in `a`'s value and in the body: a global `b` is not renamed there.
        let out = rename_term(&form, "b", "c").unwrap();
        assert_eq!(out.to_sexpr().to_string(), form.to_sexpr().to_string());
        // A free name is renamed; renaming one to a member's name is a capture.
        let out = rename_term(&form, "g", "h").unwrap();
        assert_eq!(
            out.to_sexpr().to_string(),
            "(def d (letrec ((a (fn (x) (b x))) (b (fn (y) (a y)))) (b h)))"
        );
        assert!(rename_term(&form, "g", "a").is_none());
    }

    #[test]
    fn a_type_rename_reaches_letrec_annotations() {
        let form = parse_program("(def d (letrec ((a : (-> T T) (fn (x) x))) a))")
            .unwrap()
            .remove(0);
        let out = rename_type(&form, "T", "U");
        assert_eq!(
            out.to_sexpr().to_string(),
            "(def d (letrec ((a : (-> U U) (fn (x) x))) a))"
        );
    }
}
