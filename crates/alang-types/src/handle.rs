//! Typing `handle` (spec §3.3, plan H7).
//!
//! At a `handle` with context row ρ, BODY runs under `[E args | ρ]` and has type `A`. Each
//! operation clause binds the operation's arguments and a resumption `K : R -[ρ]-> T`, and its
//! body runs in ρ with type `T`; the return clause maps `A` to `T` (the identity, `A = T`, when
//! there is none). The `handle` has type `T`. Clauses become lambda chains in Core (H6).

use alang_syntax::{AstPath, Diagnostic, Handle};

use crate::core::{Core, LocalId};
use crate::effects::{Labels, RowLabels};
use crate::env::EffectInfo;
use crate::errors::{duplicate_binding, effect_error, handle_label_conflict, unknown_name};
use crate::infer::{Checker, HandleRow};
use crate::ty::{Scheme, Ty, ULabel, subst_gen};

impl Checker<'_> {
    pub(crate) fn handle(
        &mut self,
        h: &Handle,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let env = self.env;
        let (effect, slots) = resolve_clauses(env, h, path)?;
        let args: Vec<Ty> = effect
            .params
            .iter()
            .map(|_| self.tvs.fresh(self.level))
            .collect();
        let t = match expected {
            Some(t) => t.clone(),
            None => self.tvs.fresh(self.level),
        };
        // With no return clause, BODY's type is the handle's, so errors land at the body.
        let a = match h.ret {
            Some(_) => self.tvs.fresh(self.level),
            None => t.clone(),
        };
        let rho = self.eff.clone();

        // BODY, with the handled label added to the context. One label per name (H2, U3): if
        // the context already has the effect, BODY sees this handle's label in its place, and
        // the two labels' arguments are unified once the whole handle is checked; if the
        // context gains it later, `check_handle_rows` unifies them then. Either way a conflict
        // is the same `handle_label_conflict` at the handle, whatever the source order.
        let label = ULabel {
            name: effect.name.clone(),
            args: args.clone(),
        };
        let (builtin, user, tail) = self.tvs.row_parts(&rho);
        let outer = user.iter().find(|u| u.name == label.name).cloned();
        let body_eff = match &outer {
            Some(_) => {
                let mut user: Vec<ULabel> =
                    user.into_iter().filter(|u| u.name != label.name).collect();
                user.insert(0, label.clone());
                RowLabels::new(builtin, user).into_row(tail)
            }
            None => self
                .tvs
                .extend_row(env, label.clone(), rho.clone())
                // The effect is not in ρ, so a failure is a conflict among ρ's other labels.
                .map_err(|e| {
                    let row = Ty::open_row_with(Labels::EMPTY, vec![label.clone()], rho.clone());
                    effect_error(&self.tvs, &rho, &row, e, path)
                })?,
        };
        let saved = std::mem::replace(&mut self.eff, body_eff);
        let r = self.synth(&h.body, Some(&a), &path.handled());
        self.eff = saved;
        let body = r?.0;

        // Operation clauses, in the context ρ; Core keeps them in operation order.
        let mut clauses: Vec<Option<Core>> = vec![None; effect.ops.len()];
        for (i, c) in h.clauses.iter().enumerate() {
            let op = &effect.ops[slots[i]];
            let cpath = path.clause(i);
            let names: Vec<&String> = c.params.iter().chain(Some(&c.resume)).collect();
            // A backstop: the parser already rejects a clause that binds a name twice.
            for (j, n) in names.iter().enumerate() {
                if *n != "_" && names[..j].contains(n) {
                    return Err(duplicate_binding(n, &cpath.param(j)));
                }
            }
            let result = subst_gen(&op.result, &args);
            let tys: Vec<Ty> = op
                .params
                .iter()
                .map(|p| subst_gen(p, &args))
                .chain(Some(Ty::arrow(result, rho.clone(), t.clone())))
                .collect();
            let core = self.clause_lambdas(&names, tys, &c.body, &t, &cpath.clause_body())?;
            clauses[slots[i]] = Some(core);
        }
        let clauses = clauses
            .into_iter()
            .map(|c| c.expect("every operation has a clause"))
            .collect();

        // The return clause, or the identity.
        let ret = match &h.ret {
            Some(rc) => {
                let rpath = path.ret();
                let core =
                    self.clause_lambdas(&[&rc.param], vec![a], &rc.body, &t, &rpath.clause_body())?;
                Some(Box::new(core))
            }
            None => None,
        };
        let full = Ty::open_row_with(Labels::EMPTY, vec![label.clone()], rho.clone());
        if let Some(o) = outer {
            self.tvs
                .merge_duplicates(env, vec![label, o])
                .map_err(|e| handle_label_conflict(&self.tvs, &effect.name, e, path))?;
        }
        self.handle_rows.push(HandleRow {
            row: full,
            effect: effect.name.clone(),
            path: path.clone(),
            def: self.current_def.clone(),
        });
        let core = Core::Handle {
            effect: effect.name.clone(),
            inst: args,
            body: Box::new(body),
            clauses,
            ret,
        };
        Ok((core, t))
    }

    /// `Lam(n1) … Lam(nk) body`, with each binder monomorphic at its type and `body` checked
    /// against `t` in the current context.
    fn clause_lambdas(
        &mut self,
        names: &[&String],
        tys: Vec<Ty>,
        body: &alang_syntax::Expr,
        t: &Ty,
        path: &AstPath,
    ) -> Result<Core, Diagnostic> {
        let mark = self.locals_mark();
        let ids: Vec<LocalId> = names
            .iter()
            .zip(&tys)
            .map(|(n, ty)| self.new_local(n, Scheme::mono(ty.clone())))
            .collect();
        let r = self.synth(body, Some(t), path);
        self.truncate_locals(mark);
        let core = r?.0;
        Ok(ids
            .into_iter()
            .zip(tys)
            .rev()
            .fold(core, |acc, (param, param_ty)| Core::Lam {
                param,
                param_ty,
                body: Box::new(acc),
            }))
    }
}

/// The effect the clauses handle, and each clause's operation index. Every operation must have
/// exactly one clause, each with the operation's number of arguments (`type.handler_ops`).
fn resolve_clauses<'e>(
    env: &'e crate::env::Env,
    h: &Handle,
    path: &AstPath,
) -> Result<(&'e EffectInfo, Vec<usize>), Diagnostic> {
    if h.clauses.is_empty() {
        return Err(Diagnostic::new(
            "type.handler_ops",
            "this handle has no operation clause, so it handles no effect",
        )
        .at_path(path)
        .hint(
            "add a clause (OP (ARG… resume) EXPR) for each operation of the effect to handle; \
             `handle` is a keyword since V7, so a call to a function named `handle` needs that \
             function renamed with the alang that made the image",
        ));
    }
    let mut effect: Option<&EffectInfo> = None;
    let mut slots: Vec<usize> = Vec::new();
    for (i, c) in h.clauses.iter().enumerate() {
        let cpath = path.clause(i);
        let Some((e, index)) = env.op(&c.op) else {
            return Err(unknown_name(
                "resolve.unknown_var",
                "operation",
                &c.op,
                env.ops.keys().map(String::as_str),
                &cpath,
            ));
        };
        let first = *effect.get_or_insert(e);
        if e.name != first.name {
            return Err(Diagnostic::new(
                "type.handler_ops",
                format!(
                    "`{}` is an operation of `{}`, but this handle handles `{}` (from its first \
                     clause, `{}`)",
                    c.op, e.name, first.name, h.clauses[0].op
                ),
            )
            .at_path(&cpath)
            .hint(format!(
                "one handle handles one effect: remove the clause for `{}`, or handle `{}` in \
                 its own (handle …) around this one",
                c.op, e.name
            )));
        }
        if let Some(j) = slots.iter().position(|s| *s == index) {
            return Err(Diagnostic::new(
                "type.handler_ops",
                format!("`{}` already has a clause (clause {j})", c.op),
            )
            .at_path(&cpath)
            .hint(format!("remove one of the two clauses for `{}`", c.op)));
        }
        let n = e.ops[index].params.len();
        if c.params.len() != n {
            let shape = (0..n).map(|k| format!("a{k} ")).collect::<String>();
            return Err(Diagnostic::new(
                "type.handler_ops",
                format!(
                    "`{}` takes {n} argument(s), but its clause binds {} before the resumption",
                    c.op,
                    c.params.len()
                ),
            )
            .at_path(&cpath)
            .expected(n.to_string())
            .actual(c.params.len().to_string())
            .hint(format!(
                "a clause binds the operation's arguments, then the resumption: ({} ({shape}resume) EXPR)",
                c.op
            )));
        }
        slots.push(index);
    }
    let effect = effect.expect("at least one clause");
    let missing: Vec<&str> = effect
        .ops
        .iter()
        .enumerate()
        .filter(|(i, _)| !slots.contains(i))
        .map(|(_, o)| o.name.as_str())
        .collect();
    if !missing.is_empty() {
        return Err(Diagnostic::new(
            "type.handler_ops",
            format!(
                "this handle of `{}` has no clause for {}",
                effect.name,
                missing
                    .iter()
                    .map(|m| format!("`{m}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )
        .at_path(path)
        .hint(format!(
            "a handler needs one clause per operation; add a clause (OP (ARG… resume) EXPR) for: {}",
            missing.join(", ")
        )));
    }
    Ok((effect, slots))
}
