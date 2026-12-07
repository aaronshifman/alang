//! Visiting every name a form mentions, with the local binders in scope, and rebuilding the form
//! with each one replaced. Resolution, printing and namespace renames are built on it.

use alang_syntax::{
    Arm, AssumeDecl, Clause, ConformsDecl, CtorDecl, DataDecl, DataOptions, DefDecl, Diagnostic,
    EffLabel, EffRow, EffectDecl, EffectLawDecl, Expr, Form, Handle, LawDecl, LetRec, OpDecl,
    Pattern, PropDecl, RecBind, RefinesDecl, RequiresDecl, RetClause, SpecDecl, TopLevel, Type,
};

/// Where a name occurs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Site<'a> {
    /// A definition in an expression: a name no local binder in scope binds. Also the operation
    /// a handler clause handles.
    Term,
    /// A data type in a type, or a user effect in a row.
    Type,
    /// A constructor in an expression or pattern.
    Ctor,
    /// A local binder: a `fn` parameter, a `let` binding or a pattern variable.
    Local,
    /// The name a `def` defines.
    DefBinder,
    /// The name a `data` or an `effect` defines.
    DataBinder,
    /// A constructor a `data` declares, with the data type's name as written.
    CtorBinder(&'a str),
    /// An operation an `effect` declares, with the effect's name as written.
    OpBinder(&'a str),
}

/// Called for each name with its site and the local binders in scope (innermost last). It returns
/// the replacement, or a diagnostic; the walk then keeps the old name and carries on. `Local`
/// sites are only checked: the replacement must be the name itself, because the walk compares
/// later uses against the original binder.
pub(crate) type MapFn<'f> = dyn FnMut(Site<'_>, &str, &[String]) -> Result<String, Diagnostic> + 'f;

struct Walk<'a, 'f> {
    f: &'a mut MapFn<'f>,
    locals: Vec<String>,
    errs: Vec<Diagnostic>,
}

impl Walk<'_, '_> {
    fn name(&mut self, site: Site<'_>, n: &str) -> String {
        match (self.f)(site, n, &self.locals) {
            Ok(s) => s,
            Err(d) => {
                self.errs.push(d);
                n.to_string()
            }
        }
    }

    /// Visits a local binder and brings it into scope.
    fn local(&mut self, n: &str) -> String {
        let out = self.name(Site::Local, n);
        self.locals.push(n.to_string());
        out
    }

    fn ty(&mut self, t: &Type) -> Type {
        match t {
            Type::Var(_) => t.clone(),
            Type::Con(n, args) => {
                let n = self.name(Site::Type, n);
                let mut out = Vec::new();
                for a in args {
                    out.push(self.ty(a));
                }
                Type::Con(n, out)
            }
            Type::Fun(args, r) => {
                let mut out = Vec::new();
                for a in args {
                    out.push(self.ty(a));
                }
                Type::Fun(out, Box::new(self.ty(r)))
            }
            Type::Forall(vs, b) => Type::Forall(vs.clone(), Box::new(self.ty(b))),
            Type::Eff(r, b) => {
                let r = self.row(r);
                Type::Eff(r, Box::new(self.ty(b)))
            }
            Type::Row(r) => Type::Row(self.row(r)),
        }
    }

    /// A row's user effects are `Type` sites; builtin labels and the tail are not names.
    fn row(&mut self, r: &EffRow) -> EffRow {
        let mut labels = Vec::new();
        for l in &r.labels {
            labels.push(match l {
                EffLabel::Builtin(_) => l.clone(),
                EffLabel::User(n, args) => {
                    let n = self.name(Site::Type, n);
                    let mut out = Vec::new();
                    for a in args {
                        out.push(self.ty(a));
                    }
                    EffLabel::User(n, out)
                }
            });
        }
        EffRow {
            labels,
            tail: r.tail.clone(),
        }
    }

    fn pattern(&mut self, p: &Pattern) -> Pattern {
        match p {
            Pattern::Wild | Pattern::Lit(_) => p.clone(),
            Pattern::Var(n) => Pattern::Var(self.local(n)),
            Pattern::Ctor(c, ps) => {
                let c = self.name(Site::Ctor, c);
                let mut out = Vec::new();
                for p in ps {
                    out.push(self.pattern(p));
                }
                Pattern::Ctor(c, out)
            }
        }
    }

    fn exprs(&mut self, es: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        for e in es {
            out.push(self.expr(e));
        }
        out
    }

    fn expr(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Lit(_) | Expr::Hole(_) => e.clone(),
            Expr::Var(n) if self.locals.iter().any(|l| l == n) => e.clone(),
            Expr::Var(n) => Expr::Var(self.name(Site::Term, n)),
            Expr::Ctor(c, args) => {
                let c = self.name(Site::Ctor, c);
                Expr::Ctor(c, self.exprs(args))
            }
            Expr::App(f, args) => {
                let f = self.expr(f);
                Expr::App(Box::new(f), self.exprs(args))
            }
            Expr::Fn(ps, b) => {
                let mark = self.locals.len();
                let mut params = Vec::new();
                for p in ps {
                    params.push(self.local(p));
                }
                let b = self.expr(b);
                self.locals.truncate(mark);
                Expr::Fn(params, Box::new(b))
            }
            Expr::Let(binds, b) => {
                let mark = self.locals.len();
                let mut out = Vec::new();
                for (n, v) in binds {
                    let v = self.expr(v);
                    out.push((self.local(n), v));
                }
                let b = self.expr(b);
                self.locals.truncate(mark);
                Expr::Let(out, Box::new(b))
            }
            Expr::If(a, b, c) => {
                let a = self.expr(a);
                let b = self.expr(b);
                let c = self.expr(c);
                Expr::If(Box::new(a), Box::new(b), Box::new(c))
            }
            Expr::Match(s, arms) => {
                let s = self.expr(s);
                let mut out = Vec::new();
                for arm in arms {
                    let mark = self.locals.len();
                    let pat = self.pattern(&arm.pat);
                    let rhs = self.expr(&arm.rhs);
                    self.locals.truncate(mark);
                    out.push(Arm { pat, rhs });
                }
                Expr::Match(Box::new(s), out)
            }
            Expr::The(t, x) => {
                let t = self.ty(t);
                Expr::The(Box::new(t), Box::new(self.expr(x)))
            }
            Expr::Quote(x) => Expr::Quote(Box::new(self.expr(x))),
            Expr::Splice(x) => Expr::Splice(Box::new(self.expr(x))),
            Expr::Handle(h) => Expr::Handle(Box::new(self.handle(h))),
            Expr::LetRec(lr) => Expr::LetRec(Box::new(self.letrec(lr))),
        }
    }

    /// Every member is a local before any value is visited: each is in scope in every value and
    /// in the body.
    fn letrec(&mut self, lr: &LetRec) -> LetRec {
        let mark = self.locals.len();
        let names: Vec<String> = lr.binds.iter().map(|b| self.local(&b.name)).collect();
        let mut binds = Vec::new();
        for (b, name) in lr.binds.iter().zip(names) {
            let ann = b.ann.as_ref().map(|t| self.ty(t));
            let value = self.expr(&b.value);
            binds.push(RecBind { name, ann, value });
        }
        let body = self.expr(&lr.body);
        self.locals.truncate(mark);
        LetRec { binds, body }
    }

    /// A clause's operation is a `Term` site that no local shadows or captures (it names an
    /// operation, never a variable), so it is visited with no locals in scope. Its binders
    /// shadow in its body, as `fn` parameters do.
    fn handle(&mut self, h: &Handle) -> Handle {
        let body = self.expr(&h.body);
        let mut clauses = Vec::new();
        for c in &h.clauses {
            let outer = std::mem::take(&mut self.locals);
            let op = self.name(Site::Term, &c.op);
            self.locals = outer;
            let mark = self.locals.len();
            let mut params = Vec::new();
            for p in &c.params {
                params.push(self.local(p));
            }
            let resume = self.local(&c.resume);
            let body = self.expr(&c.body);
            self.locals.truncate(mark);
            clauses.push(Clause {
                op,
                params,
                resume,
                body,
            });
        }
        let ret = h.ret.as_ref().map(|r| {
            let mark = self.locals.len();
            let param = self.local(&r.param);
            let body = self.expr(&r.body);
            self.locals.truncate(mark);
            RetClause { param, body }
        });
        Handle { body, clauses, ret }
    }
}

impl Walk<'_, '_> {
    fn top(&mut self, form: &TopLevel) -> TopLevel {
        let w = self;
        match form {
            TopLevel::Def(d) => {
                let name = w.name(Site::DefBinder, &d.name);
                let ann = d.ann.as_ref().map(|t| w.ty(t));
                let body = w.expr(&d.body);
                TopLevel::Def(DefDecl { name, ann, body })
            }
            TopLevel::Data(d) => {
                let name = w.name(Site::DataBinder, &d.name);
                let options = DataOptions {
                    opaque: d.options.opaque,
                    generate_via: d
                        .options
                        .generate_via
                        .as_ref()
                        .map(|f| w.name(Site::Term, f)),
                    canonical_via: d
                        .options
                        .canonical_via
                        .as_ref()
                        .map(|g| w.name(Site::Term, g)),
                };
                let mut ctors = Vec::new();
                for c in &d.ctors {
                    ctors.push(match c {
                        CtorDecl::Plain { name: cn, fields } => {
                            let cn = w.name(Site::CtorBinder(&d.name), cn);
                            let mut fs = Vec::new();
                            for t in fields {
                                fs.push(w.ty(t));
                            }
                            CtorDecl::Plain {
                                name: cn,
                                fields: fs,
                            }
                        }
                        CtorDecl::Gadt { name: cn, sig } => {
                            let cn = w.name(Site::CtorBinder(&d.name), cn);
                            CtorDecl::Gadt {
                                name: cn,
                                sig: w.ty(sig),
                            }
                        }
                    });
                }
                TopLevel::Data(DataDecl {
                    name,
                    params: d.params.clone(),
                    options,
                    ctors,
                })
            }
            TopLevel::Effect(e) => {
                let name = w.name(Site::DataBinder, &e.name);
                let mut ops = Vec::new();
                for o in &e.ops {
                    let op = w.name(Site::OpBinder(&e.name), &o.name);
                    ops.push(OpDecl {
                        name: op,
                        sig: w.ty(&o.sig),
                    });
                }
                // A law row's name is not a binder; its body is walked as a law's is.
                let mut laws = Vec::new();
                for l in &e.laws {
                    laws.push(LawDecl {
                        name: l.name.clone(),
                        body: w.expr(&l.body),
                    });
                }
                TopLevel::Effect(EffectDecl {
                    name,
                    params: e.params.clone(),
                    ops,
                    laws,
                })
            }
        }
    }

    fn form(&mut self, form: &Form) -> Form {
        match form {
            Form::Top(t) => Form::Top(self.top(t)),
            // Resolved like a spec's target.
            Form::AssumeTotal(a) => Form::AssumeTotal(AssumeDecl {
                name: self.name(Site::DefBinder, &a.name),
            }),
            Form::Spec(s) => {
                let name = self.name(Site::DefBinder, &s.name);
                let ty = self.ty(&s.ty);
                let mut props = Vec::new();
                for p in &s.props {
                    props.push(PropDecl {
                        name: p.name.clone(),
                        body: self.expr(&p.body),
                    });
                }
                let mut requires = Vec::new();
                for r in &s.requires {
                    requires.push(RequiresDecl {
                        name: r.name.clone(),
                        body: self.expr(&r.body),
                    });
                }
                Form::Spec(SpecDecl {
                    name,
                    ty,
                    requires,
                    props,
                })
            }
            Form::Law(l) => {
                let name = self.name(Site::DefBinder, &l.name);
                Form::Law(LawDecl {
                    name,
                    body: self.expr(&l.body),
                })
            }
            Form::Refines(r) => {
                let name = self.name(Site::DefBinder, &r.name);
                let imp = self.name(Site::Term, &r.imp);
                let model = self.name(Site::Term, &r.model);
                let via = r.via.as_ref().map(|n| self.name(Site::Term, n));
                let when = r.when.as_ref().map(|n| self.name(Site::Term, n));
                Form::Refines(RefinesDecl {
                    name,
                    imp,
                    model,
                    via,
                    when,
                })
            }
            // An effect law binds nothing: its effect is a reference and its name a row name.
            Form::EffectLaw(l) => {
                let effect = self.name(Site::Type, &l.effect);
                Form::EffectLaw(EffectLawDecl {
                    effect,
                    law: LawDecl {
                        name: l.law.name.clone(),
                        body: self.expr(&l.law.body),
                    },
                })
            }
            Form::Conforms(c) => {
                let handler = self.name(Site::Term, &c.handler);
                let effect = self.name(Site::Type, &c.effect);
                Form::Conforms(ConformsDecl {
                    handler,
                    effect,
                    law: c.law.clone(),
                })
            }
        }
    }
}

/// `form` with every name replaced by `f`, or every diagnostic `f` returned. A spec's or law's
/// name is a `DefBinder`; property names are not visited.
pub(crate) fn map_form(form: &Form, f: &mut MapFn<'_>) -> Result<Form, Vec<Diagnostic>> {
    let mut w = Walk {
        f,
        locals: Vec::new(),
        errs: Vec::new(),
    };
    let out = w.form(form);
    if w.errs.is_empty() {
        Ok(out)
    } else {
        Err(w.errs)
    }
}

/// `map_form` for a stored `TopLevel`.
pub(crate) fn map_top(form: &TopLevel, f: &mut MapFn<'_>) -> Result<TopLevel, Vec<Diagnostic>> {
    let mut w = Walk {
        f,
        locals: Vec::new(),
        errs: Vec::new(),
    };
    let out = w.top(form);
    if w.errs.is_empty() {
        Ok(out)
    } else {
        Err(w.errs)
    }
}

/// `e` with every name replaced by `f`, or every diagnostic `f` returned.
pub(crate) fn map_expr(e: &Expr, f: &mut MapFn<'_>) -> Result<Expr, Vec<Diagnostic>> {
    let mut w = Walk {
        f,
        locals: Vec::new(),
        errs: Vec::new(),
    };
    let out = w.expr(e);
    if w.errs.is_empty() {
        Ok(out)
    } else {
        Err(w.errs)
    }
}

/// `t` with every name replaced by `f` (data types and user effects, all `Site::Type`), or every
/// diagnostic `f` returned.
pub(crate) fn map_type(t: &Type, f: &mut MapFn<'_>) -> Result<Type, Vec<Diagnostic>> {
    let mut w = Walk {
        f,
        locals: Vec::new(),
        errs: Vec::new(),
    };
    let out = w.ty(t);
    if w.errs.is_empty() {
        Ok(out)
    } else {
        Err(w.errs)
    }
}

/// `map_type` for an effect row.
pub(crate) fn map_row(r: &EffRow, f: &mut MapFn<'_>) -> Result<EffRow, Vec<Diagnostic>> {
    let mut w = Walk {
        f,
        locals: Vec::new(),
        errs: Vec::new(),
    };
    let out = w.row(r);
    if w.errs.is_empty() {
        Ok(out)
    } else {
        Err(w.errs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::{parse_expr, parse_forms};

    fn sites(src: &str) -> Vec<String> {
        let form = parse_forms(src).unwrap().remove(0);
        let mut seen = Vec::new();
        map_form(&form, &mut |site, n, locals| {
            seen.push(format!("{site:?} {n} {}", locals.len()));
            Ok(n.to_string())
        })
        .unwrap();
        seen
    }

    #[test]
    fn every_name_is_visited_with_its_locals() {
        assert_eq!(
            sites(
                "(def f : (-> (List Int) Int) (fn (xs) (match xs ((Cons x _) (g x xs)) ((Nil) (let ((y 1)) (h y))))))"
            ),
            vec![
                "DefBinder f 0",
                "Type List 0",
                "Type Int 0",
                "Type Int 0",
                "Local xs 0",
                "Ctor Cons 1",
                "Local x 1",
                "Term g 2",
                "Ctor Nil 1",
                "Local y 1",
                "Term h 2",
            ]
        );
        assert_eq!(
            sites("(data (T a) (A a) (B : (-> Int (T Int))))"),
            vec![
                "DataBinder T 0",
                "CtorBinder(\"T\") A 0",
                "CtorBinder(\"T\") B 0",
                "Type Int 0",
                "Type T 0",
                "Type Int 0",
            ]
        );
    }

    #[test]
    fn data_via_names_are_terms() {
        let form = parse_forms("(data (T a) (generate-via f) (canonical-via g) (A a))")
            .unwrap()
            .remove(0);
        let mut seen = Vec::new();
        let up = map_form(&form, &mut |site, n, _| {
            seen.push(format!("{site:?} {n}"));
            Ok(if site == Site::Term {
                format!("ns.{n}")
            } else {
                n.to_string()
            })
        })
        .unwrap();
        assert_eq!(&seen[..3], ["DataBinder T", "Term f", "Term g"]);
        assert_eq!(
            up.to_sexpr().to_string(),
            "(data (T a) (generate-via ns.f) (canonical-via ns.g) (A a))"
        );
    }

    #[test]
    fn names_are_replaced_and_errors_collected() {
        let form = parse_forms("(def f (fn (x) (g (h x))))").unwrap().remove(0);
        let up = map_form(&form, &mut |site, n, _| {
            Ok(if site == Site::Term {
                format!("ns.{n}")
            } else {
                n.to_string()
            })
        })
        .unwrap();
        assert_eq!(
            up.to_sexpr().to_string(),
            "(def f (fn (x) (ns.g (ns.h x))))"
        );
        let ds = map_form(&form, &mut |site, n, _| {
            if site == Site::Term {
                Err(Diagnostic::new("t", n.to_string()))
            } else {
                Ok(n.to_string())
            }
        })
        .unwrap_err();
        let msgs: Vec<&str> = ds.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(msgs, vec!["g", "h"]);
    }

    #[test]
    fn specs_and_laws_are_visited() {
        let seen = sites("(spec f : (-> Int Int) (prop p (fn (n) (f n))))");
        assert_eq!(
            seen,
            vec![
                "DefBinder f 0",
                "Type Int 0",
                "Type Int 0",
                "Local n 0",
                "Term f 1"
            ]
        );
        let seen = sites("(law l (fn (xs) (g xs)))");
        assert_eq!(seen, vec!["DefBinder l 0", "Local xs 0", "Term g 1"]);
    }

    #[test]
    fn locals_shadow_globals_and_lets_are_sequential() {
        assert_eq!(
            sites("(def f (fn (g) (g (let ((a 1) (b a)) (h b a)))))"),
            vec![
                "DefBinder f 0",
                "Local g 0",
                "Local a 1",
                "Local b 2",
                "Term h 3"
            ]
        );
    }

    #[test]
    fn letrec_members_are_local_in_every_value_and_the_body() {
        // `g` is local inside `f`'s value even though it is bound after it; `h` stays a term;
        // the annotation's types are visited; nothing leaks past the letrec.
        assert_eq!(
            sites(
                "(def k (fn (z) (k (letrec ((f : (-> Int Int) (fn (x) (g x))) (g (fn (y) (h (f y))))) (g 1)))))"
            ),
            vec![
                "DefBinder k 0",
                "Local z 0",
                "Term k 1",
                "Local f 1",
                "Local g 2",
                "Type Int 3",
                "Type Int 3",
                "Local x 3",
                "Local y 3",
                "Term h 4",
            ]
        );
    }

    #[test]
    fn names_inside_the_quote_and_splice_are_visited() {
        assert_eq!(
            sites("(def f (the (List Int) (quote (g (splice (h (Cons 1 (Nil))))))))"),
            vec![
                "DefBinder f 0",
                "Type List 0",
                "Type Int 0",
                "Term g 0",
                "Term h 0",
                "Ctor Cons 0",
                "Ctor Nil 0",
            ]
        );
    }

    #[test]
    fn constructors_and_types_are_rebuilt() {
        let form = parse_forms("(def f : (T Int) (match x ((A y) (B y))))")
            .unwrap()
            .remove(0);
        let up = map_form(&form, &mut |site, n, _| {
            Ok(match site {
                Site::Ctor | Site::Type => format!("ns.{n}"),
                _ => n.to_string(),
            })
        })
        .unwrap();
        assert_eq!(
            up.to_sexpr().to_string(),
            "(def f : (ns.T ns.Int) (match x ((ns.A y) (ns.B y))))"
        );
    }

    #[test]
    fn effects_handlers_and_user_labels_are_visited() {
        assert_eq!(
            sites("(effect (State s) (get : (-> s)) (put : (-> s (Box s))))"),
            vec![
                "DataBinder State 0",
                "OpBinder(\"State\") get 0",
                "OpBinder(\"State\") put 0",
                "Type Box 0",
            ]
        );
        assert_eq!(
            sites(
                "(def f : (-> (H [(State Int) | e]) (! [io Log] Int)) \
                 (fn (h) (handle (g h) (put (v k) (k v)) (return (x) (r x)))))"
            ),
            vec![
                "DefBinder f 0",
                "Type H 0",
                "Type State 0",
                "Type Int 0",
                "Type Log 0",
                "Type Int 0",
                "Local h 0",
                "Term g 1",
                "Term put 0",
                "Local v 1",
                "Local k 2",
                "Local x 1",
                "Term r 2",
            ]
        );
    }

    #[test]
    fn map_expr_walks_a_bare_expression() {
        let e = parse_expr("(fn (x) (g x))").unwrap();
        let out = map_expr(&e, &mut |site, n, _| {
            Ok(if site == Site::Term {
                format!("ns.{n}")
            } else {
                n.to_string()
            })
        })
        .unwrap();
        assert_eq!(out.to_sexpr().to_string(), "(fn (x) (ns.g x))");
    }
}
