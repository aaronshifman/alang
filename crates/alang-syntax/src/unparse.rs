//! Surface AST → `Sexpr`. Together with `Sexpr`'s `Display` this is the canonical printer.

use std::iter::once;

use crate::ast::*;
use crate::sexpr::Sexpr;

fn sym(s: &str) -> Sexpr {
    Sexpr::Symbol(s.to_string())
}

fn head_and(head: Sexpr, rest: impl IntoIterator<Item = Sexpr>) -> Sexpr {
    Sexpr::List(once(head).chain(rest).collect())
}

impl Lit {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            Lit::Int(n) => Sexpr::Int(*n),
            Lit::Float(x) => Sexpr::Float(*x),
            Lit::Str(s) => Sexpr::Str(s.clone()),
            Lit::Bytes(b) => Sexpr::Bytes(b.clone()),
            Lit::Char(c) => Sexpr::Char(*c),
            Lit::Bool(b) => sym(if *b { "true" } else { "false" }),
            Lit::Unit => sym("unit"),
        }
    }
}

impl Type {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            Type::Var(n) => sym(n),
            Type::Con(n, args) if args.is_empty() => sym(n),
            Type::Con(n, args) => head_and(sym(n), args.iter().map(Type::to_sexpr)),
            Type::Fun(args, res) => head_and(
                sym("->"),
                args.iter().map(Type::to_sexpr).chain(once(res.to_sexpr())),
            ),
            Type::Forall(vs, body) => Sexpr::List(vec![
                sym("forall"),
                Sexpr::List(vs.iter().map(|v| sym(v)).collect()),
                body.to_sexpr(),
            ]),
            Type::Eff(row, t) => Sexpr::List(vec![sym("!"), row.to_sexpr(), t.to_sexpr()]),
            Type::Row(row) => row.to_sexpr(),
        }
    }
}

impl EffLabel {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            EffLabel::Builtin(n) => sym(n),
            EffLabel::User(n, args) if args.is_empty() => sym(n),
            EffLabel::User(n, args) => head_and(sym(n), args.iter().map(Type::to_sexpr)),
        }
    }
}

impl EffRow {
    pub fn to_sexpr(&self) -> Sexpr {
        match (&self.tail, self.labels.is_empty()) {
            (Some(v), true) => sym(v),
            _ => {
                let mut items: Vec<Sexpr> = self.labels.iter().map(EffLabel::to_sexpr).collect();
                if let Some(v) = &self.tail {
                    items.push(sym("|"));
                    items.push(sym(v));
                }
                Sexpr::Bracket(items)
            }
        }
    }
}

impl AssumeDecl {
    pub fn to_sexpr(&self) -> Sexpr {
        Sexpr::List(vec![sym("assume-total"), sym(&self.name)])
    }
}

impl Pattern {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            Pattern::Wild => sym("_"),
            Pattern::Var(n) => sym(n),
            Pattern::Lit(l) => l.to_sexpr(),
            Pattern::Ctor(n, ps) => head_and(sym(n), ps.iter().map(Pattern::to_sexpr)),
        }
    }
}

impl Expr {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            Expr::Lit(l) => l.to_sexpr(),
            Expr::Var(n) => sym(n),
            Expr::Ctor(n, args) => head_and(sym(n), args.iter().map(Expr::to_sexpr)),
            Expr::App(f, args) => head_and(f.to_sexpr(), args.iter().map(Expr::to_sexpr)),
            Expr::Fn(ps, body) => Sexpr::List(vec![
                sym("fn"),
                Sexpr::List(ps.iter().map(|p| sym(p)).collect()),
                body.to_sexpr(),
            ]),
            // Y1: a `let` that discards every binding is how `(do …)` parses; it prints back as
            // `do`, the one canonical text for it.
            Expr::Let(binds, body) if !binds.is_empty() && binds.iter().all(|(n, _)| n == "_") => {
                head_and(
                    sym("do"),
                    binds
                        .iter()
                        .map(|(_, e)| e.to_sexpr())
                        .chain(once(body.to_sexpr())),
                )
            }
            Expr::Let(binds, body) => Sexpr::List(vec![
                sym("let"),
                Sexpr::List(
                    binds
                        .iter()
                        .map(|(n, e)| Sexpr::List(vec![sym(n), e.to_sexpr()]))
                        .collect(),
                ),
                body.to_sexpr(),
            ]),
            Expr::If(c, t, e) => {
                Sexpr::List(vec![sym("if"), c.to_sexpr(), t.to_sexpr(), e.to_sexpr()])
            }
            Expr::Match(s, arms) => head_and(
                sym("match"),
                once(s.to_sexpr()).chain(
                    arms.iter()
                        .map(|a| Sexpr::List(vec![a.pat.to_sexpr(), a.rhs.to_sexpr()])),
                ),
            ),
            Expr::The(t, e) => Sexpr::List(vec![sym("the"), t.to_sexpr(), e.to_sexpr()]),
            Expr::Quote(e) => Sexpr::List(vec![sym("quote"), e.to_sexpr()]),
            Expr::Splice(e) => Sexpr::List(vec![sym("splice"), e.to_sexpr()]),
            Expr::Handle(h) => h.to_sexpr(),
            Expr::LetRec(lr) => Sexpr::List(vec![
                sym("letrec"),
                Sexpr::List(
                    lr.binds
                        .iter()
                        .map(|b| {
                            let mut v = vec![sym(&b.name)];
                            if let Some(t) = &b.ann {
                                v.push(sym(":"));
                                v.push(t.to_sexpr());
                            }
                            v.push(b.value.to_sexpr());
                            Sexpr::List(v)
                        })
                        .collect(),
                ),
                lr.body.to_sexpr(),
            ]),
            Expr::Hole(h) => Sexpr::Symbol(match &h.name {
                Some(n) => format!("?{n}"),
                None => "?".to_string(),
            }),
        }
    }
}

/// A handler clause: `(HEAD (BINDER ...) BODY)`.
fn clause_sexpr<'a>(
    head: &str,
    binders: impl IntoIterator<Item = &'a String>,
    body: &Expr,
) -> Sexpr {
    Sexpr::List(vec![
        sym(head),
        Sexpr::List(binders.into_iter().map(|b| sym(b)).collect()),
        body.to_sexpr(),
    ])
}

impl Handle {
    pub fn to_sexpr(&self) -> Sexpr {
        let clauses = self
            .clauses
            .iter()
            .map(|c| clause_sexpr(&c.op, c.params.iter().chain(once(&c.resume)), &c.body));
        let ret = self
            .ret
            .iter()
            .map(|r| clause_sexpr("return", once(&r.param), &r.body));
        head_and(
            sym("handle"),
            once(self.body.to_sexpr()).chain(clauses).chain(ret),
        )
    }
}

/// `NAME` or `(NAME p ...)`: the head of a `data` or `effect` form.
fn decl_head(name: &str, params: &[Name]) -> Sexpr {
    if params.is_empty() {
        sym(name)
    } else {
        head_and(sym(name), params.iter().map(|p| sym(p)))
    }
}

impl TopLevel {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            TopLevel::Effect(e) => {
                let ops = e
                    .ops
                    .iter()
                    .map(|o| Sexpr::List(vec![sym(&o.name), sym(":"), o.sig.to_sexpr()]));
                let laws = e.laws.iter().map(|l| law_row(&l.name, &l.body));
                head_and(
                    sym("effect"),
                    once(decl_head(&e.name, &e.params)).chain(ops).chain(laws),
                )
            }
            TopLevel::Def(d) => {
                let mut v = vec![sym("def"), sym(&d.name)];
                if let Some(t) = &d.ann {
                    v.push(sym(":"));
                    v.push(t.to_sexpr());
                }
                v.push(d.body.to_sexpr());
                Sexpr::List(v)
            }
            TopLevel::Data(d) => {
                let head = decl_head(&d.name, &d.params);
                let ctors = d.ctors.iter().map(|c| match c {
                    CtorDecl::Plain { name, fields } => {
                        head_and(sym(name), fields.iter().map(Type::to_sexpr))
                    }
                    CtorDecl::Gadt { name, sig } => {
                        Sexpr::List(vec![sym(name), sym(":"), sig.to_sexpr()])
                    }
                });
                let o = &d.options;
                let opts = o
                    .opaque
                    .then(|| head_and(sym("opaque"), []))
                    .into_iter()
                    .chain(
                        o.generate_via
                            .iter()
                            .map(|f| head_and(sym("generate-via"), [sym(f)])),
                    )
                    .chain(
                        o.canonical_via
                            .iter()
                            .map(|g| head_and(sym("canonical-via"), [sym(g)])),
                    );
                head_and(sym("data"), once(head).chain(opts).chain(ctors))
            }
        }
    }
}

/// `(law NAME BODY)`: a free-standing law, or a law row of an effect.
fn law_row(name: &str, body: &Expr) -> Sexpr {
    Sexpr::List(vec![sym("law"), sym(name), body.to_sexpr()])
}

/// Canonical program text: one form per line.
pub fn print_program(forms: &[TopLevel]) -> String {
    forms
        .iter()
        .map(|f| f.to_sexpr().to_string())
        .collect::<Vec<_>>()
        .join("\n")
}

impl RefinesDecl {
    pub fn to_sexpr(&self) -> Sexpr {
        let mut out = vec![
            sym("refines"),
            sym(&self.name),
            sym(&self.imp),
            sym(&self.model),
        ];
        if let Some(a) = &self.via {
            out.extend([sym("via"), sym(a)]);
        }
        if let Some(i) = &self.when {
            out.extend([sym("when"), sym(i)]);
        }
        Sexpr::List(out)
    }
}

impl Form {
    pub fn to_sexpr(&self) -> Sexpr {
        match self {
            Form::Top(t) => t.to_sexpr(),
            Form::Spec(s) => {
                head_and(
                    sym("spec"),
                    [sym(&s.name), sym(":"), s.ty.to_sexpr()]
                        .into_iter()
                        .chain(s.requires.iter().map(|r| {
                            Sexpr::List(vec![sym("requires"), sym(&r.name), r.body.to_sexpr()])
                        }))
                        .chain(s.props.iter().map(|p| {
                            Sexpr::List(vec![sym("prop"), sym(&p.name), p.body.to_sexpr()])
                        })),
                )
            }
            Form::Law(l) => law_row(&l.name, &l.body),
            Form::Refines(r) => r.to_sexpr(),
            Form::AssumeTotal(a) => a.to_sexpr(),
            Form::EffectLaw(l) => Sexpr::List(vec![
                sym("effect-law"),
                sym(&l.effect),
                sym(&l.law.name),
                l.law.body.to_sexpr(),
            ]),
            Form::Conforms(c) => head_and(
                sym("conforms"),
                [sym(&c.handler), sym(&c.effect)]
                    .into_iter()
                    .chain(c.law.iter().map(|l| sym(l))),
            ),
        }
    }
}
