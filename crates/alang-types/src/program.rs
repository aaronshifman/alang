//! Entry points: standalone expressions and batches of top-level forms.

use std::collections::{BTreeSet, HashSet};

use alang_syntax::{AstPath, DefDecl, Diagnostic, Expr, Pattern, TopLevel};

use crate::annot::{Holes, VarKind, annotation};
use crate::errors::{
    duplicate_labels, has_std_fs, not_first_order, not_sendable, unhandled_effect, unify_error,
    user_effect_in_task, with_std_fs_hint,
};
use crate::print::{Namer, type_text};

use crate::core::Core;
use crate::effects::{Labels, RowLabels};
use crate::env::{Env, TypeInfo};
use crate::finalize::Finalizer;
use crate::holes::HoleReport;
use crate::infer::{Checker, Owner, TvRef, Watch, is_value};
use crate::instance::Shape;
use crate::ty::{Scheme, SchemeVar, TaskFlag, TvId, Ty, argument_rows, subst_gen, subst_scheme};

/// Checks a standalone expression (for `eval`/`typeof`). Its type is always generalized: nothing
/// else can refer to it, so this is sound even when it is not a syntactic value.
pub fn check_expr(env: &Env, e: &Expr) -> Result<CheckedDef, Vec<Diagnostic>> {
    check_expr_at(env, e, "expr")
}

/// `check_expr`, with diagnostic paths rooted at `root` (a spec's property is rooted at
/// `target/prop/body`).
pub fn check_expr_at(env: &Env, e: &Expr, root: &str) -> Result<CheckedDef, Vec<Diagnostic>> {
    check_expr_watch(env, e, root, None, &[])
        .map(|(c, _)| c)
        .map_err(|r| r.diagnostics)
}

/// What checking found out about a watched lambda (`check_expr_watching`,
/// `check_program_watching`). The debugger checks an expression as a thunk inside the frame's
/// code and watches the thunk: its row is what the expression may do.
#[derive(Debug, Clone)]
pub struct Watched {
    /// The labels of the row of its innermost arrow: what its body may do when it is applied.
    /// An open tail (a row variable or skolem) is dropped.
    pub labels: Labels,
    /// The names of the user effect labels of that row, in row order, without repeats (V7).
    pub user: Vec<String>,
    /// Its type, as the enclosing definition's scheme is typed: `Gen(i)` for the
    /// definition-wide type parameters (`CheckedDef.tyvars`), `RowGen(j)` for the definition's
    /// quantified row variables; other free row variables are closed, and other free type
    /// variables are `Unit`. The parameters in `instance` are their types there instead. Inside a GADT arm, a type the arm knows to be concrete may show
    /// as the skolem it refines (this only affects display).
    pub ty: Ty,
    /// The enclosing definition's type variables the paused frame's values showed, with the
    /// type assumed for each while the lambda's body was checked (D1.5), in scheme order.
    pub instance: Vec<(String, String)>,
    /// Its type variables two of the frame's values disagreed on (impossible in a well-typed
    /// run); they stayed rigid.
    pub clashes: Vec<String>,
}

/// Why a watched check (`check_expr_watching`, `check_program_watching`) failed: its
/// diagnostics, and whether the paused instance was assumed at the watched lambda (D1.5).
/// When it was not, the same check without `held` fails the same way.
#[derive(Debug, Clone)]
pub struct Refused {
    pub diagnostics: Vec<Diagnostic>,
    pub assumed: bool,
}

/// `diagnostics` as `ck`'s check fails with them.
fn refused(ck: &Checker, diagnostics: Vec<Diagnostic>) -> Refused {
    let assumed = ck.watch.as_ref().is_some_and(|w| !w.instance.is_empty());
    Refused {
        diagnostics,
        assumed,
    }
}

/// `check_expr_at`, also returning what was found about the lambda at `at`. None when no
/// lambda is at `at`. `held`: the paused frame's visible locals, whose values the lambda's
/// body is typed at (D1.5); empty for none.
pub fn check_expr_watching(
    env: &Env,
    e: &Expr,
    root: &str,
    at: &AstPath,
    held: &[(String, Shape<String>)],
) -> Result<(CheckedDef, Option<Watched>), Refused> {
    check_expr_watch(env, e, root, Some(at), held)
}

/// Starts watching the lambda at `at`, if any, with `held` the paused frame's visible locals.
fn watch(ck: &mut Checker, at: Option<&AstPath>, held: &[(String, Shape<String>)]) {
    ck.watch = at.map(|p| Watch {
        at: p.clone(),
        found: None,
        held: held.to_vec(),
        instance: Vec::new(),
        assumed: Vec::new(),
        clashes: Vec::new(),
    });
}

/// `fin.finish` for definition `def`, with what was found about the watched lambda when it is
/// in `def`.
fn finish_watched(
    ck: &Checker,
    fin: Finalizer,
    core: Core,
    def: &str,
) -> (Core, Vec<SchemeVar>, Option<Watched>) {
    let Some((w, (_, lam, row))) = ck.watch.as_ref().and_then(|w| {
        let found = w.found.as_ref().filter(|(d, _, _)| d == def)?;
        Some((w, found))
    }) else {
        let (body, tyvars) = fin.finish(core);
        return (body, tyvars, None);
    };
    // The assumed skolems' `Gen` indices: the definition's own, so known before `finish_with`.
    let assumed: Vec<(u32, Ty)> = w
        .assumed
        .iter()
        .filter_map(
            |(id, t)| match fin.scheme_ty(&Ty::Skolem(*id, String::new())) {
                Ty::Gen(i) => Some((i, t.clone())),
                _ => None,
            },
        )
        .collect();
    let (body, tyvars, ty) = fin.finish_with(core, lam);
    // The lambda's type at the instance: the variables the frame's values showed are those
    // values' types there, wherever they occur (in a type fixed only after the lambda, too).
    let args: Vec<Ty> = (0..tyvars.len() as u32)
        .map(|i| {
            assumed
                .iter()
                .find(|(j, _)| *j == i)
                .map_or(Ty::Gen(i), |(_, t)| t.clone())
        })
        .collect();
    let ty = subst_gen(&ty, &args);
    // `row_parts` panics on a non-row; this is always a row `lambda` built (`fresh_row`), and
    // unification only binds a row variable to a row.
    let (labels, user, _) = ck.tvs.row_parts(row);
    let mut names: Vec<String> = Vec::new();
    for u in user {
        if !names.contains(&u.name) {
            names.push(u.name);
        }
    }
    let watched = Watched {
        labels,
        user: names,
        ty,
        instance: w.instance.clone(),
        clashes: w.clashes.clone(),
    };
    (body, tyvars, Some(watched))
}

fn check_expr_watch(
    env: &Env,
    e: &Expr,
    root: &str,
    at: Option<&AstPath>,
    held: &[(String, Shape<String>)],
) -> Result<(CheckedDef, Option<Watched>), Refused> {
    let mut ck = Checker::new(env);
    watch(&mut ck, at, held);
    ck.level = 1;
    ck.enter_def(root);
    ck.eff = ck.tvs.fresh_row(1);
    ck.begin_body(e, &AstPath::root(root));
    let (core, ty) = ck
        .synth(e, None, &AstPath::root(root))
        .and_then(|r| ck.finish_body().map(|()| r))
        .map_err(|d| refused(&ck, vec![d]))?;
    ck.level = 0;
    let mut errs = Vec::new();
    task_row_fixpoint(
        &mut ck,
        &HashSet::from([root.to_string()]),
        &HashSet::new(),
        &mut errs,
    );
    errs.extend(ck.decide_heap_reads(None));
    if !errs.is_empty() {
        return Err(refused(&ck, errs));
    }
    let rpath = AstPath::root(root);
    let errs: Vec<Diagnostic> = ck
        .check_handle_rows(0, true)
        .into_iter()
        .map(|(_, d)| d)
        .collect();
    if !errs.is_empty() {
        return Err(refused(&ck, errs));
    }
    ck.tvs
        .merge_nested(env, &ty)
        .map_err(|e| refused(&ck, vec![duplicate_labels(&ck.tvs, &ty, e, &rpath)]))?;
    ck.tvs
        .collapse_links(env, 0, &[ty.clone(), ck.eff.clone()])
        .map_err(|(e, task, call, at)| {
            refused(&ck, vec![unify_error(&ck.tvs, &task, &call, e, &at)])
        })?;
    // What evaluating the expression does; the rest of its row is closed before generalizing.
    let (effects, user, tail) = ck.tvs.row_parts(&ck.eff);
    if !user.is_empty() {
        let d = unhandled_effect("this expression", &user, &rpath)
            .hint("wrap the expression in (handle …), with a clause for each operation");
        return Err(refused(&ck, vec![d]));
    }
    if let Some(t) = tail {
        let _ = ck.tvs.unify(env, &t, &Ty::pure_row());
    }
    let q = ck.tvs.quantifiable(&ty, 0);
    let qr = ck.tvs.quantifiable_rows(&ty, 0);
    let scheme = ck.tvs.close_over(&ty, &q, &qr);
    let top: Vec<(Ty, SchemeVar)> = q
        .into_iter()
        .map(Ty::Var)
        .zip(scheme.vars.iter().cloned())
        .collect();
    let top_rows: Vec<Ty> = qr.into_iter().map(Ty::Var).collect();
    let fin = Finalizer::new(&ck.tvs, &ck.local_schemes, &top, &top_rows);
    let ty = fin.scheme_ty(&ty);
    let (body, tyvars, watched) = finish_watched(&ck, fin, core, root);
    let def = CheckedDef {
        name: root.to_string(),
        scheme: Scheme {
            vars: scheme.vars,
            rows: scheme.rows,
            task_rows: scheme.task_rows,
            ty,
        },
        tyvars,
        effects,
        body,
        holes: crate::holes::reports(&ck, root),
    };
    Ok((def, watched))
}

/// A checked top-level definition.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedDef {
    pub name: String,
    pub scheme: Scheme,
    /// Definition-wide type parameters, referred to as `Gen(i)` in `body`. The first
    /// `scheme.vars.len()` are the scheme's; the rest belong to generalized inner `let`s.
    pub tyvars: Vec<SchemeVar>,
    /// The labels evaluating the definition performs (A6): a non-value's body runs on first
    /// use, so a reference to it has these effects.
    pub effects: Labels,
    pub body: Core,
    /// The definition's typed holes (TH1), in number order; empty without holes.
    pub holes: Vec<HoleReport>,
}

/// The result of checking a batch: the environment extended with its data types and
/// definitions, and the definitions in source order.
#[derive(Debug, Clone)]
pub struct Checked {
    pub env: Env,
    pub defs: Vec<CheckedDef>,
}

struct Pending {
    order: usize,
    name: String,
    core: Core,
    ty: Ty,
    top: Vec<Ty>,
    /// The quantified row variables, in scheme order. Until `close_group`, an annotated
    /// definition's row skolems.
    top_rows: Vec<Ty>,
    /// The labels evaluating the definition performs (A6), set by `close_group`.
    effects: Labels,
}

/// Checks a batch of top-level forms against `env`. All or nothing: on any error, every
/// diagnostic is returned and nothing is added.
pub fn check_program(env: &Env, forms: &[TopLevel]) -> Result<Checked, Vec<Diagnostic>> {
    check_batch(env, forms, None, &[], ViaChecks::Declared(&[]))
        .map(|(c, _)| c)
        .map_err(|r| r.diagnostics)
}

/// How a batch's check treats the data options' functions (A1).
#[derive(Debug, Clone, Copy)]
pub enum ViaChecks<'a> {
    /// Check none: a pass over a batch's data types alone, whose via functions come with the
    /// batch's code in a later pass.
    Defer,
    /// Check the options of every type the batch declares, these types counted among them, and
    /// each option whose function the batch defines. `check_program` passes no extra types;
    /// the code pass after a `Defer` pass passes the batch's data types.
    Declared(&'a [String]),
}

/// `check_program`, with the data options' checks as `via` says.
pub fn check_program_with(
    env: &Env,
    forms: &[TopLevel],
    via: ViaChecks,
) -> Result<Checked, Vec<Diagnostic>> {
    check_batch(env, forms, None, &[], via)
        .map(|(c, _)| c)
        .map_err(|r| r.diagnostics)
}

/// `check_program`, also returning what was found about the lambda at `at`, as
/// `check_expr_watching` does. `held`: the paused frame's visible locals, whose values the
/// lambda's body is typed at (D1.5); empty for none.
pub fn check_program_watching(
    env: &Env,
    forms: &[TopLevel],
    at: &AstPath,
    held: &[(String, Shape<String>)],
) -> Result<(Checked, Option<Watched>), Refused> {
    check_batch(env, forms, Some(at), held, ViaChecks::Declared(&[]))
}

fn check_batch(
    env: &Env,
    forms: &[TopLevel],
    at: Option<&AstPath>,
    held: &[(String, Shape<String>)],
    via: ViaChecks,
) -> Result<(Checked, Option<Watched>), Refused> {
    let mut env = env.clone();
    // Assumptions about definitions outside the batch apply from the start.
    for n in env.assumed.clone() {
        env.assume_total(&n);
    }
    // Data types and effects, in dependency order (H4).
    let mut errs = crate::effdecl::check_type_decls(&mut env, forms);

    // Definition names.
    let mut seen = HashSet::new();
    let mut defs: Vec<(usize, &DefDecl)> = Vec::new();
    for (order, d) in forms
        .iter()
        .filter_map(|f| match f {
            TopLevel::Def(d) => Some(d),
            TopLevel::Data(_) | TopLevel::Effect(_) => None,
        })
        .enumerate()
    {
        let path = AstPath::root(d.name.clone());
        if env.builtins.contains_key(&d.name) {
            errs.push(
                Diagnostic::new(
                    "resolve.builtin_name",
                    format!("`{}` is a built-in", d.name),
                )
                .at_path(&path)
                .hint("built-ins cannot be redefined; choose another name"),
            );
        } else if env.globals.contains_key(&d.name)
            || env.ops.contains_key(&d.name)
            || !seen.insert(d.name.clone())
        {
            errs.push(
                Diagnostic::new(
                    "resolve.duplicate_def",
                    format!("`{}` is already defined", d.name),
                )
                .at_path(&path),
            );
        } else {
            defs.push((order, d));
        }
    }

    let env = env;
    let mut ck = Checker::new(&env);
    watch(&mut ck, at, held);
    let mut failed: HashSet<String> = HashSet::new();
    let mut pending: Vec<Pending> = Vec::new();

    // Annotations.
    // Each with its batch scheme (holes replaced by shared row variables, explicit rows
    // renumbered `0..k`) and the names of its explicit row variables, in `RowGen` order.
    let mut annotated: Vec<(usize, &DefDecl, Scheme, Vec<String>)> = Vec::new();
    for &(order, d) in &defs {
        let Some(t) = &d.ann else {
            continue;
        };
        let tpath = AstPath::root(d.name.clone()).ty();
        match annotation(&env, t, &tpath, Holes::Quantify) {
            Ok(a)
                if (!a.scheme.vars.is_empty() || a.rows.iter().any(Option::is_some))
                    && !is_value(&d.body) =>
            {
                errs.push(value_restriction_annotated(&d.name, &tpath));
                fail(&mut ck, &mut failed, &d.name);
            }
            Ok(a) => {
                // Holes are shared, level-0 row variables: every use in the batch sees the same
                // row, and the definition's own body decides it.
                let gens: Vec<Ty> = (0..a.scheme.vars.len() as u32).map(Ty::Gen).collect();
                let mut k = 0;
                let row_map: Vec<Ty> = a
                    .rows
                    .iter()
                    .map(|r| match r {
                        Some(_) => {
                            k += 1;
                            Ty::RowGen(k - 1)
                        }
                        None => ck.tvs.fresh_row(0),
                    })
                    .collect();
                let batch = Scheme {
                    vars: a.scheme.vars.clone(),
                    rows: k,
                    task_rows: vec![],
                    ty: subst_scheme(&a.scheme.ty, &gens, &row_map),
                };
                let row_names: Vec<String> = a.rows.iter().flatten().cloned().collect();
                ck.batch.insert(d.name.clone(), batch.clone());
                ck.annotated.insert(d.name.clone());
                annotated.push((order, d, batch, row_names));
            }
            Err(e) => {
                errs.push(e);
                fail(&mut ck, &mut failed, &d.name);
            }
        }
    }

    // A syntactic lambda's partial applications are pure: uses refresh their rows.
    for &(_, d) in &defs {
        if let Some(n) = lambda_params(&d.body) {
            ck.lambda_arity.insert(d.name.clone(), n.max(1));
        }
    }

    // The whole batch, one strongly connected component at a time, in dependency order (A8):
    // a group's rows and evaluation effects are final before its users are checked.
    let order: Vec<(usize, &DefDecl)> = defs
        .iter()
        .copied()
        .filter(|(_, d)| !failed.contains(&d.name))
        .collect();
    // Totality (A10): the references that may not terminate, each of which adds `div`.
    ck.div_sites = crate::total::div_sites(&order.iter().map(|(_, d)| *d).collect::<Vec<_>>());
    let deps = dependencies(&order);
    for scc in sccs(&deps) {
        let members: Vec<(usize, &DefDecl)> = scc.iter().map(|&i| order[i]).collect();
        // Each member's evaluation row (A6).
        for (_, d) in &members {
            let r = ck.tvs.fresh_row(0);
            ck.eval_rows.insert(d.name.clone(), r);
        }

        // 1. Unannotated members, one sub-component at a time (edges among them only), against
        //    the annotated members' annotations.
        let inferred: Vec<(usize, &DefDecl)> = members
            .iter()
            .copied()
            .filter(|(_, d)| d.ann.is_none())
            .collect();
        for sub in sccs(&dependencies(&inferred)) {
            let sub: Vec<(usize, &DefDecl)> = sub.iter().map(|&i| inferred[i]).collect();
            check_inferred(&mut ck, &sub, &mut pending, &mut failed, &mut errs);
        }

        // 2. Annotated members, against their skolemized annotations.
        for (order, d, s, row_names) in annotated
            .iter()
            .filter(|(_, d, _, _)| members.iter().any(|(_, m)| m.name == d.name))
        {
            ck.level = 1;
            ck.enter_def(&d.name);
            ck.eff = ck.eval_rows[&d.name].clone();
            let skolems: Vec<Ty> = s
                .vars
                .iter()
                .map(|v| ck.tvs.fresh_skolem(&v.name))
                .collect();
            let row_skolems: Vec<Ty> = row_names
                .iter()
                .map(|n| ck.tvs.fresh_row_skolem(n))
                .collect();
            let ty = subst_scheme(&s.ty, &skolems, &row_skolems);
            ck.scoped_tyvars = s
                .vars
                .iter()
                .map(|v| v.name.clone())
                .zip(skolems.iter().cloned())
                .map(|(n, t)| (n, t, VarKind::Type))
                .chain(
                    row_names
                        .iter()
                        .cloned()
                        .zip(row_skolems.iter().cloned())
                        .map(|(n, t)| (n, t, VarKind::Row)),
                )
                .collect();
            ck.record_owners(Owner::Global(d.name.clone()), &skolems);
            ck.record_row_owners(Owner::Global(d.name.clone()), &row_skolems);
            ck.top_splice = true;
            let path = AstPath::root(d.name.clone()).body();
            ck.begin_body(&d.body, &path);
            let r = ck
                .synth(&d.body, Some(&ty), &path)
                .and_then(|r| ck.finish_body().map(|()| r));
            ck.scoped_tyvars.clear();
            ck.level = 0;
            match r {
                // The scheme quantifies the explicit row variables and, for a value, the holes
                // left free (A3); `close_group` decides which.
                Ok((core, _)) => pending.push(Pending {
                    order: *order,
                    name: d.name.clone(),
                    core,
                    ty,
                    top: skolems,
                    top_rows: row_skolems,
                    effects: Labels::EMPTY,
                }),
                Err(e) => {
                    errs.push(e);
                    failed.insert(d.name.clone());
                }
            }
        }

        // 3. Close the group.
        close_group(&mut ck, &members, &mut pending, &failed, &mut errs);
    }

    // First-order fixpoint: flag instantiations, then pull the flags back into the schemes.
    loop {
        for u in ck.uses.clone() {
            let flags = scheme_flags(&ck, &u.owner);
            for (i, fo) in flags.iter().enumerate() {
                if *fo {
                    // An error here means a violation, which the final pass reports.
                    let _ = ck.tvs.require_first_order(&env, &u.inst[i]);
                }
            }
        }
        let mut changed = false;
        for (r, owners) in ck.owners.clone() {
            let fo = match r {
                TvRef::Var(v) => ck.tvs.var_first_order(v),
                TvRef::Skolem(s) => ck.tvs.skolem_first_order(s),
            };
            if fo {
                for (owner, i) in owners {
                    let s = scheme_mut(&mut ck, &owner);
                    if !s.vars[i as usize].first_order {
                        s.vars[i as usize].first_order = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Sendable fixpoint, the same shape as the first-order one.
    loop {
        for u in ck.uses.clone() {
            for (i, s) in scheme_sendable(&ck, &u.owner).iter().enumerate() {
                if *s {
                    let origin = owner_name(&ck, &u.owner);
                    // An error here means a violation, which the final pass reports.
                    let _ = ck.tvs.require_sendable(&env, &u.inst[i], &origin);
                }
            }
        }
        let mut changed = false;
        for (r, owners) in ck.owners.clone() {
            let s = match r {
                TvRef::Var(v) => ck.tvs.var_sendable(v),
                TvRef::Skolem(s) => ck.tvs.skolem_sendable(s),
            };
            if s {
                for (owner, i) in owners {
                    let sc = scheme_mut(&mut ck, &owner);
                    if !sc.vars[i as usize].sendable {
                        sc.vars[i as usize].sendable = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for u in &ck.uses {
        if failed.contains(&u.def) || matches!(&u.owner, Owner::Global(n) if failed.contains(n)) {
            continue;
        }
        for (i, fo) in scheme_flags(&ck, &u.owner).iter().enumerate() {
            if *fo && let Some(bad) = ck.tvs.first_order_violation(&env, &u.inst[i]) {
                errs.push(not_first_order(&ck.tvs, &bad, &u.path));
            }
        }
        for (i, s) in scheme_sendable(&ck, &u.owner).iter().enumerate() {
            if *s && let Some(c) = ck.tvs.sendable_violation(&env, &u.inst[i]) {
                let origin = owner_name(&ck, &u.owner);
                let t = ck.tvs.zonk(&u.inst[i]);
                errs.push(not_sendable(&ck.tvs, &origin, &t, &c, &u.path));
            }
        }
    }

    if !errs.is_empty() {
        return Err(refused(&ck, errs));
    }

    // Finalize, in source order.
    pending.sort_by_key(|p| p.order);
    let mut out_env = env.clone();
    let mut checked = Vec::new();
    let mut watched = None;
    for p in pending {
        let vars = ck.batch[&p.name].vars.clone();
        let top: Vec<(Ty, SchemeVar)> = p.top.iter().cloned().zip(vars.iter().cloned()).collect();
        let fin = Finalizer::new(&ck.tvs, &ck.local_schemes, &top, &p.top_rows);
        let scheme = Scheme {
            vars,
            rows: p.top_rows.len() as u32,
            task_rows: ck.tvs.task_rows_of(&p.top_rows),
            ty: fin.scheme_ty(&p.ty),
        }
        .keep_argument_task_rows();
        let (body, tyvars, w) = finish_watched(&ck, fin, p.core, &p.name);
        let holes = crate::holes::reports(&ck, &p.name);
        watched = watched.or(w);
        out_env.globals.insert(p.name.clone(), scheme.clone());
        if !p.effects.is_empty() {
            out_env.effects.insert(p.name.clone(), p.effects);
        }
        if crate::effects::core_reads_function(&out_env, &body, &|t| t.clone()) {
            out_env.heap_readers.insert(p.name.clone());
        }
        // The checked definition keeps its own rows (A11); the environment applies the claim.
        if out_env.assumed.contains(&p.name) {
            out_env.assume_total(&p.name);
        }
        checked.push(CheckedDef {
            name: p.name,
            scheme,
            tyvars,
            effects: p.effects,
            body,
            holes,
        });
    }
    check_options(&mut out_env, forms, &defs, via, &mut errs);
    if !errs.is_empty() {
        return Err(refused(&ck, errs));
    }
    Ok((
        Checked {
            env: out_env,
            defs: checked,
        },
        watched,
    ))
}

/// Attaches the data types' pseudo-constructors (A2) and checks the options the batch touches
/// (A1): both of every type it declares, at the type's option, and, of any other type, each
/// option whose function it (re)defines, at that definition.
fn check_options(
    env: &mut Env,
    forms: &[TopLevel],
    defs: &[(usize, &DefDecl)],
    via: ViaChecks,
    errs: &mut Vec<Diagnostic>,
) {
    use crate::via::{ViaRole, check_via_role};
    crate::via::attach_via_ctors(env);
    let ViaChecks::Declared(also) = via else {
        return;
    };
    let batch_defs: BTreeSet<&str> = defs.iter().map(|(_, d)| d.name.as_str()).collect();
    let declared: BTreeSet<&str> = forms
        .iter()
        .filter_map(|f| match f {
            TopLevel::Data(d) => Some(d.name.as_str()),
            TopLevel::Def(_) | TopLevel::Effect(_) => None,
        })
        .chain(also.iter().map(String::as_str))
        .collect();
    // Per name the type is known by: a twin's key holds its canonical type's `DataInfo`, but
    // its options name the functions in its own namespace (A1.5).
    for (name, info) in &env.types {
        let TypeInfo::Data(d) = info else { continue };
        // A key with `#` is a version no current name is bound to (the store's `T#hash`, still
        // used by code an update has not moved yet): a via function is checked against the
        // types that name it now.
        if name.contains('#') {
            continue;
        }
        let ours = declared.contains(name.as_str());
        let before = errs.len();
        // Where the round-trip check (A8) goes: the type's canonical-via, or the via function
        // this batch defines (g's when it defines both).
        let mut pair_at = None;
        for role in ViaRole::ALL {
            let Some(f) = role.function_for(d, name) else {
                continue;
            };
            let at = if ours {
                AstPath::root(name.clone()).child(role.option())
            } else if batch_defs.contains(f.as_str()) {
                AstPath::root(f)
            } else {
                continue;
            };
            errs.extend(check_via_role(env, d, name, role, &at));
            pair_at = Some(at);
        }
        if errs.len() == before
            && let Some(at) = pair_at
        {
            errs.extend(crate::via::check_round_trip(env, d, name, &at));
        }
    }
}

/// Checks one strongly connected component of unannotated definitions (A8, step 1): values are
/// generalized together, a non-value gets a monomorphic type, or `type.value_restriction` when
/// type variables are left. Rows are decided by `close_group`.
fn check_inferred(
    ck: &mut Checker,
    members: &[(usize, &DefDecl)],
    pending: &mut Vec<Pending>,
    failed: &mut HashSet<String>,
    errs: &mut Vec<Diagnostic>,
) {
    ck.level = 1;
    let vars: Vec<Ty> = members.iter().map(|_| ck.tvs.fresh(1)).collect();
    for ((_, d), v) in members.iter().zip(&vars) {
        ck.batch.insert(d.name.clone(), Scheme::mono(v.clone()));
        // A lambda's skeleton, so that every use sees the arrows whose rows it refreshes.
        if let Some(&n) = ck.lambda_arity.get(&d.name) {
            let skeleton = (0..n).fold(ck.tvs.fresh(1), |acc, _| {
                let a = ck.tvs.fresh(1);
                let e = ck.tvs.fresh_row(1);
                Ty::arrow(a, e, acc)
            });
            let env = ck.env;
            ck.tvs
                .unify(env, v, &skeleton)
                .expect("a fresh variable unifies with anything");
        }
    }
    let mut cores = Vec::new();
    let mut scc_failed = false;
    for ((_, d), v) in members.iter().zip(&vars) {
        ck.enter_def(&d.name);
        ck.eff = ck.eval_rows[&d.name].clone();
        ck.top_splice = true;
        let path = AstPath::root(d.name.clone()).body();
        ck.begin_body(&d.body, &path);
        match ck
            .synth(&d.body, Some(v), &path)
            .and_then(|r| ck.finish_body().map(|()| r))
        {
            Ok((c, _)) => cores.push(c),
            Err(e) => {
                errs.push(e);
                scc_failed = true;
            }
        }
    }
    ck.level = 0;
    // One label per name (H2) before anything is quantified: a merge binds variables, which
    // must not happen to one already chosen as a quantifier. `close_group` repeats both checks
    // as a backstop (and for annotated members).
    if !scc_failed {
        let conflicts = ck.check_handle_rows(0, true);
        scc_failed = !conflicts.is_empty();
        errs.extend(conflicts.into_iter().map(|(_, d)| d));
    }
    if !scc_failed {
        let env = ck.env;
        for ((_, d), v) in members.iter().zip(&vars) {
            if let Err(e) = ck.tvs.merge_nested(env, v) {
                errs.push(duplicate_labels(
                    &ck.tvs,
                    v,
                    e,
                    &AstPath::root(d.name.clone()),
                ));
                scc_failed = true;
            }
        }
    }
    if scc_failed {
        for (_, d) in members {
            fail(ck, failed, &d.name);
        }
        return;
    }
    let all_values = members.iter().all(|(_, d)| is_value(&d.body));
    if all_values {
        errs.extend(ck.decide_heap_reads(Some(0)));
    }
    for (((order, d), v), core) in members.iter().zip(&vars).zip(cores) {
        if all_values {
            let q = ck.tvs.quantifiable(v, 0);
            let qr = ck.tvs.quantifiable_rows(v, 0);
            let scheme = ck.tvs.close_over(v, &q, &qr);
            // Later sub-components see the scheme with its pinned rows free, at level 0 (H37).
            ck.tvs.lower_pinned(v, 0);
            let top: Vec<Ty> = q.into_iter().map(Ty::Var).collect();
            ck.record_owners(Owner::Global(d.name.clone()), &top);
            ck.batch.insert(d.name.clone(), scheme);
            pending.push(Pending {
                order: *order,
                name: d.name.clone(),
                core,
                ty: v.clone(),
                top,
                top_rows: vec![],
                effects: Labels::EMPTY,
            });
        } else {
            let mut fv = Vec::new();
            ck.tvs.free_vars(v, &mut fv);
            if !fv.is_empty() {
                let mut used = BTreeSet::new();
                free_globals(&d.body, &mut Vec::new(), &mut used);
                if !used.iter().any(|n| failed.contains(n)) {
                    let vr = value_restriction(ck, &d.name, v);
                    errs.push(holes_left_open(ck, &d.name, &fv, vr));
                }
                fail(ck, failed, &d.name);
                continue;
            }
            let t = ck.tvs.zonk(v);
            ck.batch.insert(d.name.clone(), Scheme::mono(t.clone()));
            pending.push(Pending {
                order: *order,
                name: d.name.clone(),
                core,
                ty: t,
                top: vec![],
                top_rows: vec![],
                effects: Labels::EMPTY,
            });
        }
    }
}

/// Makes the copy of a member's latent row at a use include the row (H39): `copy ⊇ tail`, as
/// row subsumption. Arguments of a label both name are unified. Then, by the two rows' final
/// tails:
/// - the copy's tail is flexible: it is bound to `[missing | the row's final tail]`, so the copy
///   holds the row's tail *variable* (a parameter's row, an instance's row) and not only its
///   labels, while the row gets none of the copy's extra labels;
/// - the copy's tail is closed or rigid and the row's is flexible: the row can't stay open
///   under it, so the row's tail becomes the copy's tail, with the copy's builtins the row
///   lacks (builtins are shared, as before H39; user labels are not). A label the copy lacks
///   is `type.effect_mismatch`;
/// - both are fixed: they must be the same, with nothing missing.
///
/// Whether anything was bound.
fn include_latent(
    ck: &mut Checker,
    tail: &Ty,
    copy: &Ty,
    path: &AstPath,
) -> Result<bool, Diagnostic> {
    let (_, want_user, _) = ck.tvs.row_parts(tail);
    let (_, have_user, _) = ck.tvs.row_parts(copy);
    for w in &want_user {
        if let Some(h) = have_user.iter().find(|h| h.name == w.name) {
            for (a, b) in h.args.iter().zip(&w.args) {
                ck.unify_at(a, b, path)?;
            }
        }
    }
    let (want, want_user, want_tail) = ck.tvs.row_parts(tail);
    let (have, have_user, copy_tail) = ck.tvs.row_parts(copy);
    let want = RowLabels::new(want, want_user);
    let have = RowLabels::new(have, have_user);
    let missing = want.minus(&have);
    if missing.is_empty() && (want_tail.is_none() || copy_tail == want_tail) {
        return Ok(false);
    }
    match (copy_tail, want_tail) {
        (Some(Ty::Var(c)), want_tail) => {
            let level = ck.tvs.level(c);
            let rest = match want_tail {
                Some(t) => t,
                None => ck.tvs.fresh_row(level),
            };
            ck.eff = Ty::Var(c);
            ck.level = level;
            ck.unify_effect(&missing.into_row(Some(rest)), path)?;
        }
        (copy_tail, Some(Ty::Var(t))) if missing.is_empty() => {
            let level = ck.tvs.level(t);
            ck.eff = Ty::Var(t);
            ck.level = level;
            // Only builtins are shared back (H39): a user label the copy has and the row
            // lacks (a `handle` around the use) stays out of the row.
            let back = have.builtin.minus(want.builtin);
            ck.unify_effect(&RowLabels::new(back, vec![]).into_row(copy_tail), path)?;
        }
        (_, want_tail) => {
            // Reports the mismatch: the copy can't take what it lacks.
            ck.eff = copy.clone();
            ck.level = 0;
            let rest = match want_tail {
                Some(t) => t,
                None => ck.tvs.fresh_row(0),
            };
            ck.unify_effect(&have.union(&missing).into_row(Some(rest)), path)?;
        }
    }
    Ok(true)
}

/// The builtin labels of a use's copy that its member's latent row lacks go into the row (H39):
/// builtins stay shared. Whether anything was added.
fn share_builtins(
    ck: &mut Checker,
    tail: &Ty,
    copy: &Ty,
    path: &AstPath,
) -> Result<bool, Diagnostic> {
    let (have, _, _) = ck.tvs.row_parts(tail);
    let back = ck.tvs.row_parts(copy).0.minus(have);
    if back.is_empty() {
        return Ok(false);
    }
    match ck.tvs.row_parts(tail).2 {
        Some(Ty::Var(v)) => {
            let level = ck.tvs.level(v);
            let rest = ck.tvs.fresh_row(level);
            ck.eff = Ty::Var(v);
            ck.level = level;
            ck.unify_effect(&Ty::open_row(back, rest), path)?;
        }
        _ => {
            ck.eff = tail.clone();
            ck.level = 0;
            ck.add_labels(back, path)?;
        }
    }
    Ok(true)
}

/// Ends a group: its evaluation rows become label sets, and its free rows are closed
/// (non-values, A9) or quantified (values). Later groups then see final schemes.
///
/// Non-values are closed first, so a row variable shared with a value is never quantified by
/// the value while the non-value keeps it: a non-value's type is monomorphic.
fn close_group(
    ck: &mut Checker,
    members: &[(usize, &DefDecl)],
    pending: &mut [Pending],
    failed: &HashSet<String>,
    errs: &mut Vec<Diagnostic>,
) {
    let env = ck.env;
    let names: HashSet<String> = members.iter().map(|(_, d)| d.name.clone()).collect();
    // Heap reads are decided before any row is closed or quantified.
    errs.extend(ck.decide_heap_reads(None));
    // References to members require their labels: add them until nothing changes
    // (adding labels to a context can grow another member's evaluation row).
    let refs = std::mem::take(&mut ck.group_refs);
    let latent = std::mem::take(&mut ck.latent_refs);
    let (saved_eff, saved_level) = (ck.eff.clone(), ck.level);
    let mut bad: HashSet<usize> = HashSet::new();
    let mut bad_latent: HashSet<usize> = HashSet::new();
    loop {
        let mut changed = false;
        // Uses of members include their latent rows' final labels (H39).
        for (i, (tail, copy, path)) in latent.iter().enumerate() {
            if bad_latent.contains(&i) {
                continue;
            }
            match include_latent(ck, tail, copy, path)
                .and_then(|a| Ok(share_builtins(ck, tail, copy, path)? | a))
            {
                Ok(c) => changed |= c,
                Err(e) => {
                    errs.push(e);
                    bad_latent.insert(i);
                }
            }
        }
        for (i, (context, name, path)) in refs.iter().enumerate() {
            if bad.contains(&i) {
                continue;
            }
            let want = ck.tvs.row_parts(&ck.eval_rows[name]).0;
            let (have, _, tail) = ck.tvs.row_parts(context);
            if have.contains(want) {
                continue;
            }
            // The missing labels go into the context's flexible tail (pinned, H37), bound on
            // its own so that nothing else in the context changes level. With no flexible tail
            // the context can't take them: unifying it with them reports the mismatch.
            let added = match tail {
                Some(Ty::Var(v)) => {
                    let level = ck.tvs.level(v);
                    let rest = ck.tvs.fresh_row(level);
                    ck.eff = Ty::Var(v);
                    ck.level = level;
                    ck.unify_effect(&Ty::open_row(want.minus(have), rest), path)
                }
                _ => {
                    ck.eff = context.clone();
                    ck.level = 0;
                    ck.add_labels(want, path)
                }
            };
            match added {
                Ok(()) => changed = true,
                Err(e) => {
                    errs.push(e);
                    bad.insert(i);
                }
            }
        }
        if !changed {
            break;
        }
    }
    ck.eff = saved_eff.clone();
    ck.level = saved_level;
    // Nothing of the group is generalized from here on but its final schemes: the pinned rows
    // become the level-0 rows they stand in for (H37).
    ck.tvs.unpin_all();
    // One label per name in every `handle` body row of the group's (unfailed) definitions,
    // whatever the order the labels arrived in (H2). Annotated members get their first check here.
    ck.handle_rows.retain(|h| !failed.contains(&h.def));
    let conflicts = ck.check_handle_rows(0, true);
    ck.handle_rows.clear();
    let conflicted: HashSet<String> = conflicts.iter().map(|(d, _)| d.clone()).collect();
    errs.extend(conflicts.into_iter().map(|(_, d)| d));
    // Links whose rows are about to be quantified become sharing (H24).
    let tys: Vec<Ty> = pending
        .iter()
        .filter(|p| names.contains(&p.name))
        .map(|p| p.ty.clone())
        .chain(names.iter().filter_map(|n| ck.eval_rows.get(n).cloned()))
        .collect();
    if let Err((e, task, call, at)) = ck.tvs.collapse_links(env, 0, &tys) {
        errs.push(unify_error(&ck.tvs, &task, &call, e, &at));
    }
    // Then flags found late (collapsing can flag an annotation's row skolem) reach the
    // group's uses.
    task_row_fixpoint(ck, &names, failed, errs);
    // Collapsing can grow a member's own latent row (when it is a task row): its uses must
    // still include it (H39). Repeated until nothing changes, as above.
    loop {
        let mut changed = false;
        for (i, (tail, copy, path)) in latent.iter().enumerate() {
            if bad_latent.contains(&i) {
                continue;
            }
            match include_latent(ck, tail, copy, path)
                .and_then(|a| Ok(share_builtins(ck, tail, copy, path)? | a))
            {
                Ok(c) => changed |= c,
                Err(e) => {
                    errs.push(e);
                    bad_latent.insert(i);
                }
            }
        }
        if !changed {
            break;
        }
    }
    ck.eff = saved_eff;
    ck.level = saved_level;
    for (_, d) in members {
        if let Some(row) = ck.eval_rows.remove(&d.name) {
            let (labels, user, tail) = ck.tvs.row_parts(&row);
            if let Some(t) = tail {
                let _ = ck.tvs.unify(env, &t, &Ty::pure_row());
            }
            if failed.contains(&d.name) {
                continue;
            }
            // A CAF runs on first use, under whatever handler is installed then (H8). A
            // handle conflict in it is the error that explains a forwarded label.
            if !user.is_empty() && !conflicted.contains(&d.name) {
                errs.push(
                    unhandled_effect(
                        &format!("`{}`", d.name),
                        &user,
                        &AstPath::root(d.name.clone()).body(),
                    )
                    .hint(with_std_fs_hint(
                        "make it a function, or handle the effect inside it with (handle …)",
                        has_std_fs(&user),
                        "CAF",
                    )),
                );
            }
            ck.effects_done.insert(d.name.clone(), labels);
        }
    }
    // One label per name in every row of each member's type, before it is closed or
    // generalized (H2): `zonk` keeps only the first of two same-named labels.
    for p in pending
        .iter()
        .filter(|p| members.iter().any(|(_, d)| d.name == p.name))
        .filter(|p| !conflicted.contains(&p.name))
    {
        if let Err(e) = ck.tvs.merge_nested(env, &p.ty) {
            errs.push(duplicate_labels(
                &ck.tvs,
                &p.ty,
                e,
                &AstPath::root(p.name.clone()),
            ));
        }
    }
    let (values, non_values): (Vec<_>, Vec<_>) =
        members.iter().partition(|(_, d)| is_value(&d.body));
    for (_, d) in non_values {
        let Some(p) = pending.iter_mut().find(|p| p.name == d.name) else {
            continue;
        };
        p.effects = ck.effects_done[&d.name];
        let ty = ck.tvs.zonk(&p.ty);
        let mut free = Vec::new();
        ck.tvs.free_row_vars(&ty, &mut free);
        if !free.is_empty() {
            ck.closed_rows.insert(d.name.clone());
        }
        for v in free {
            let _ = ck.tvs.unify(env, &Ty::Var(v), &Ty::pure_row());
        }
        // Another member's rigid row variable reached this monomorphic type (through a use of
        // it in that member's body). Closing it would give its users a type the member did not
        // check it at, so it is the value restriction.
        let mut tails = Vec::new();
        row_tails(&ck.tvs.zonk(&p.ty), &mut tails);
        if tails.iter().any(|t| matches!(t, Ty::Skolem(..))) {
            let ts = type_text(&ck.tvs.to_surface(&p.ty, &mut Namer::new()));
            errs.push(
                Diagnostic::new(
                    "type.value_restriction",
                    format!(
                        "`{}` has type {ts}, whose effects depend on another definition's row \
                         variable, but its body is not a value, so it cannot be generalized",
                        d.name
                    ),
                )
                .at_path(&AstPath::root(d.name.clone()))
                .actual(ts)
                .hint("annotate it with a closed row, e.g. (! [] T), or make it a function"),
            );
        }
    }
    for (_, d) in values {
        let Some(p) = pending.iter_mut().find(|p| p.name == d.name) else {
            continue;
        };
        p.effects = ck.effects_done[&d.name];
        // The quantified rows: the definition's own row skolems and every row variable left
        // free, numbered by first occurrence.
        let mut tails = Vec::new();
        row_tails(&ck.tvs.zonk(&p.ty), &mut tails);
        p.top_rows = tails
            .into_iter()
            .filter(|t| match t {
                Ty::Skolem(..) => p.top_rows.contains(t),
                Ty::Var(_) => true,
                _ => false,
            })
            .collect();
        // Later groups instantiate the final scheme.
        let vars = ck.batch[&d.name].vars.clone();
        let top: Vec<(Ty, SchemeVar)> = p.top.iter().cloned().zip(vars.iter().cloned()).collect();
        let fin = Finalizer::new(&ck.tvs, &ck.local_schemes, &top, &p.top_rows);
        let scheme = Scheme {
            vars,
            rows: p.top_rows.len() as u32,
            task_rows: ck.tvs.task_rows_of(&p.top_rows),
            ty: fin.scheme_ty(&p.ty),
        }
        .keep_argument_task_rows();
        ck.batch.insert(d.name.clone(), scheme);
    }
    // Later groups see an assumed member as `Env::assume_total` shows a stored one (A11). Its
    // own scheme and evaluation labels, in `pending`, are unchanged.
    for (_, d) in members {
        if !env.assumed.contains(&d.name) || failed.contains(&d.name) {
            continue;
        }
        // Nor does it remove a heap read's `div` (`Env::heap_readers`).
        let reads = pending.iter().any(|p| {
            p.name == d.name
                && crate::effects::core_reads_function(env, &p.core, &|t| ck.tvs.zonk(t))
        });
        if reads {
            ck.heap_readers.insert(d.name.clone());
            continue;
        }
        if let Some(s) = ck.batch.get(&d.name) {
            let zonked = Scheme {
                ty: ck.tvs.zonk(&s.ty),
                ..s.clone()
            };
            ck.batch
                .insert(d.name.clone(), crate::effects::strip_div(env, &zonked));
        }
        if let Some(l) = ck.effects_done.get_mut(&d.name) {
            *l = l.minus(Labels::DIV);
        }
    }
}

/// Task rows found once a group's bodies are checked (H9, as the sendable fixpoint): an
/// annotation's row skolem, or a local's quantified row, flagged after a use instantiated its
/// scheme. Pulls the flags into the schemes, applies them to the uses in `defs`' bodies until
/// nothing changes, then reports the uses that break them. Later groups instantiate final
/// schemes, so a group's own uses are all that can be behind.
fn task_row_fixpoint(
    ck: &mut Checker,
    defs: &HashSet<String>,
    failed: &HashSet<String>,
    errs: &mut Vec<Diagnostic>,
) {
    let uses: Vec<crate::infer::Use> = ck
        .uses
        .iter()
        .filter(|u| defs.contains(&u.def) && !failed.contains(&u.def) && !u.rows.is_empty())
        .cloned()
        .collect();
    if uses.is_empty() {
        return;
    }
    loop {
        for u in &uses {
            let flag = TaskFlag {
                origin: owner_name(ck, &u.owner),
            };
            for j in scheme_of(ck, &u.owner).task_rows.clone() {
                if let Some(row) = u.rows.get(j as usize) {
                    // A violation is reported below. Schemes hold no links (H24), so this
                    // queues no inclusion.
                    let _ = ck.tvs.require_task_row(row, &flag, &[]);
                }
            }
        }
        let flagged: Vec<(Owner, u32)> = ck
            .row_owners
            .iter()
            .filter(|(r, _)| {
                ck.tvs.is_task_row(&match **r {
                    TvRef::Var(v) => Ty::Var(v),
                    TvRef::Skolem(id) => Ty::Skolem(id, String::new()),
                })
            })
            .flat_map(|(_, owners)| owners.iter().cloned())
            .collect();
        let mut changed = false;
        for (owner, j) in flagged {
            let sc = scheme_mut(ck, &owner);
            if !sc.task_rows.contains(&j) && argument_rows(&sc.ty).contains(&j) {
                sc.task_rows.push(j);
                sc.task_rows.sort();
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for u in &uses {
        for j in scheme_of(ck, &u.owner).task_rows.clone() {
            if let Some((label, rigid)) = u
                .rows
                .get(j as usize)
                .and_then(|r| ck.tvs.task_row_violation(r))
            {
                let origin = owner_name(ck, &u.owner);
                errs.push(user_effect_in_task(&origin, &label, rigid, &u.path));
            }
        }
    }
}

/// For each definition, the positions in `defs` of the definitions its body refers to.
fn dependencies(defs: &[(usize, &DefDecl)]) -> Vec<Vec<usize>> {
    defs.iter()
        .map(|(_, d)| {
            let mut out = BTreeSet::new();
            free_globals(&d.body, &mut Vec::new(), &mut out);
            out.iter()
                .filter_map(|n| defs.iter().position(|(_, m)| m.name == *n))
                .collect()
        })
        .collect()
}

/// The parameter count of a body that is a syntactic lambda (under `the`).
fn lambda_params(e: &Expr) -> Option<usize> {
    match e {
        Expr::The(_, e) => lambda_params(e),
        Expr::Fn(ps, _) => Some(ps.len()),
        _ => None,
    }
}

/// The distinct row tails (unbound row variables and row skolems) of zonked `t`, in order of
/// first occurrence (the traversal of `Tvs::free_row_vars`).
fn row_tails(t: &Ty, out: &mut Vec<Ty>) {
    match t {
        Ty::Con(_, xs) => xs.iter().for_each(|x| row_tails(x, out)),
        Ty::Fun(a, e, r) => {
            row_tails(a, out);
            row_tails(e, out);
            row_tails(r, out);
        }
        Ty::Row(_, u, tail) => {
            u.iter()
                .flat_map(|u| &u.args)
                .for_each(|x| row_tails(x, out));
            if let Some(tail) = tail
                && !out.contains(tail)
            {
                out.push((**tail).clone());
            }
        }
        _ => {}
    }
}

/// Marks a definition as failed and gives it the scheme `(forall (a) a)`, so that its uses
/// type-check without cascading errors.
fn fail(ck: &mut Checker, failed: &mut HashSet<String>, name: &str) {
    failed.insert(name.to_string());
    ck.batch.insert(
        name.to_string(),
        Scheme {
            vars: vec![SchemeVar {
                name: "a".into(),
                first_order: false,
                sendable: false,
            }],
            rows: 0,
            task_rows: vec![],
            ty: Ty::Gen(0),
        },
    );
}

fn scheme_of<'a>(ck: &'a Checker, owner: &Owner) -> &'a Scheme {
    match owner {
        Owner::Global(n) => &ck.batch[n],
        Owner::Local(id) => &ck.local_schemes[*id as usize],
    }
}

fn scheme_flags(ck: &Checker, owner: &Owner) -> Vec<bool> {
    scheme_of(ck, owner)
        .vars
        .iter()
        .map(|v| v.first_order)
        .collect()
}

fn scheme_sendable(ck: &Checker, owner: &Owner) -> Vec<bool> {
    scheme_of(ck, owner)
        .vars
        .iter()
        .map(|v| v.sendable)
        .collect()
}

/// How a diagnostic names the binding a use instantiates.
fn owner_name(ck: &Checker, owner: &Owner) -> String {
    match owner {
        Owner::Global(n) => n.clone(),
        Owner::Local(id) => ck.local_names[*id as usize].clone(),
    }
}

fn scheme_mut<'a>(ck: &'a mut Checker, owner: &Owner) -> &'a mut Scheme {
    match owner {
        Owner::Global(n) => ck.batch.get_mut(n).expect("owner is a batch definition"),
        Owner::Local(id) => &mut ck.local_schemes[*id as usize],
    }
}

fn value_restriction(ck: &Checker, name: &str, ty: &Ty) -> Diagnostic {
    let ts = type_text(&ck.tvs.to_surface(ty, &mut Namer::new()));
    Diagnostic::new(
        "type.value_restriction",
        format!(
            "`{name}` has type {ts}, which has undetermined type variables, but its body is not \
             a value, so it cannot be generalized"
        ),
    )
    .at_path(&AstPath::root(name.to_string()))
    .actual(ts)
    .hint("annotate it with a concrete type, or make it a function")
}

/// A value-restriction error on a definition with holes (TH1): the hint names the holes whose
/// types hold one of the open variables `fv`, since they are what leaves the type open. With
/// none, the error keeps its own hint.
fn holes_left_open(ck: &Checker, name: &str, fv: &[TvId], d: Diagnostic) -> Diagnostic {
    let mut labels: Vec<String> = Vec::new();
    for s in ck.holes.iter().filter(|s| s.def == name) {
        let mut own = Vec::new();
        ck.tvs.free_vars(&s.ty, &mut own);
        let l = s.label();
        if own.iter().any(|v| fv.contains(v)) && !labels.contains(&l) {
            labels.push(l);
        }
    }
    match labels.as_slice() {
        [] => d,
        [one] => d.hint(format!(
            "the hole {one} leaves this type open; annotate the definition with its type"
        )),
        many => d.hint(format!(
            "the holes {} leave this type open; annotate the definition with its type",
            many.join(", ")
        )),
    }
}

fn value_restriction_annotated(name: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "type.value_restriction",
        format!("`{name}` is annotated with a polymorphic type, but its body is not a value"),
    )
    .at_path(path)
    .hint("use a concrete type, or make it a function")
}

/// Names referenced by `e` that are not bound inside it.
pub(crate) fn free_globals(e: &Expr, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
    match e {
        Expr::Lit(_) | Expr::Hole(_) => {}
        Expr::Var(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        Expr::Ctor(_, args) => args.iter().for_each(|a| free_globals(a, bound, out)),
        Expr::App(f, args) => {
            free_globals(f, bound, out);
            args.iter().for_each(|a| free_globals(a, bound, out));
        }
        Expr::Fn(ps, b) => {
            let mark = bound.len();
            bound.extend(ps.iter().cloned());
            free_globals(b, bound, out);
            bound.truncate(mark);
        }
        Expr::Let(binds, b) => {
            let mark = bound.len();
            for (n, v) in binds {
                free_globals(v, bound, out);
                bound.push(n.clone());
            }
            free_globals(b, bound, out);
            bound.truncate(mark);
        }
        Expr::If(a, b, c) => {
            free_globals(a, bound, out);
            free_globals(b, bound, out);
            free_globals(c, bound, out);
        }
        Expr::Match(s, arms) => {
            free_globals(s, bound, out);
            for arm in arms {
                let mark = bound.len();
                pattern_vars(&arm.pat, bound);
                free_globals(&arm.rhs, bound, out);
                bound.truncate(mark);
            }
        }
        Expr::The(_, e) | Expr::Quote(e) | Expr::Splice(e) => free_globals(e, bound, out),
        Expr::Handle(h) => {
            free_globals(&h.body, bound, out);
            // A clause head names an operation, a global: never a local.
            for c in &h.clauses {
                out.insert(c.op.clone());
                let mark = bound.len();
                bound.extend(c.params.iter().cloned());
                bound.push(c.resume.clone());
                free_globals(&c.body, bound, out);
                bound.truncate(mark);
            }
            if let Some(r) = &h.ret {
                let mark = bound.len();
                bound.push(r.param.clone());
                free_globals(&r.body, bound, out);
                bound.truncate(mark);
            }
        }
        // Every member is in scope in every value and the body; annotations hold no term names.
        Expr::LetRec(lr) => {
            let mark = bound.len();
            bound.extend(lr.binds.iter().map(|b| b.name.clone()));
            for b in &lr.binds {
                free_globals(&b.value, bound, out);
            }
            free_globals(&lr.body, bound, out);
            bound.truncate(mark);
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

/// Tarjan's algorithm. `deps[i]` lists what `i` depends on. Components come out dependencies
/// first, each sorted.
pub(crate) fn sccs(deps: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct St<'a> {
        deps: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut St, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        let deps = s.deps;
        for &w in &deps[v] {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(iw) if s.on_stack[w] => s.low[v] = s.low[v].min(iw),
                Some(_) => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut comp = Vec::new();
            loop {
                let w = s.stack.pop().expect("v is on the stack");
                s.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort();
            s.out.push(comp);
        }
    }
    let n = deps.len();
    let mut s = St {
        deps,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}
