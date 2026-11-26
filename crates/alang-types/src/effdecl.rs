//! Checking `effect` declarations (H4, H5), and the dependency order of a batch's data and effect
//! declarations.

use std::collections::{BTreeSet, HashSet};

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, CtorDecl, DataDecl, Diagnostic, EffLabel, EffectDecl, TopLevel};

use crate::annot::{VarKind, convert_type, var_kinds};
use crate::data::check_data_batch;
use crate::effects::Labels;
use crate::env::{EffectInfo, Env, OpInfo};
use crate::ty::{Scheme, SchemeVar, Ty, ULabel};

/// Checks a batch of effect declarations and adds them to `env`, returning every error found.
/// Effects are never recursive (H4), so the declarations may only refer to effects already in
/// `env`. An effect with errors is still registered with the operations that checked, so later
/// references to it don't cascade.
///
/// Mutates `env` even when it returns errors; a caller that needs all-or-nothing behavior must
/// check against a clone of `env`.
pub fn check_effect_batch(env: &mut Env, decls: &[EffectDecl]) -> Vec<Diagnostic> {
    let mut errs = Vec::new();
    for d in decls {
        check_effect(env, d, &mut errs);
    }
    errs
}

fn check_effect(env: &mut Env, d: &EffectDecl, errs: &mut Vec<Diagnostic>) {
    let path = AstPath::root(d.name.clone());
    if env.types.contains_key(&d.name) || env.effect_decls.contains_key(&d.name) {
        errs.push(duplicate_type(&d.name, &path));
        return;
    }
    check_head(d, errs);
    // Declared first, so that its own name in an operation's type is known to be an effect
    // (the hint of `resolve.unknown_type` says so).
    register(env, d, vec![]);
    let ops = check_ops(env, d, errs);
    register(env, d, ops);
}

/// The parameters are distinct, and there is an operation.
fn check_head(d: &EffectDecl, errs: &mut Vec<Diagnostic>) {
    let path = AstPath::root(d.name.clone());
    let mut seen = HashSet::new();
    for (i, p) in d.params.iter().enumerate() {
        if !seen.insert(p) {
            errs.push(
                Diagnostic::new(
                    "resolve.duplicate_type_var",
                    format!("type parameter `{p}` is declared twice"),
                )
                .at_path(&path.param(i)),
            );
        }
    }
    if d.ops.is_empty() {
        errs.push(
            Diagnostic::new(
                "type.handler_ops",
                format!(
                    "effect `{}` has no operations: an effect needs an operation",
                    d.name
                ),
            )
            .at_path(&path)
            .hint(format!(
                "declare one, as in (effect {} (op : (-> ARG ... RESULT)))",
                d.name
            )),
        );
    }
}

/// Adds the effect and its operations to `env`, replacing any placeholder.
fn register(env: &mut Env, d: &EffectDecl, ops: Vec<OpInfo>) {
    for (index, o) in ops.iter().enumerate() {
        env.ops.insert(o.name.clone(), (d.name.clone(), index));
    }
    env.effect_decls.insert(
        d.name.clone(),
        EffectInfo {
            name: d.name.clone(),
            params: d.params.clone(),
            ops,
        },
    );
}

/// The operations that check, in declaration order.
fn check_ops(env: &Env, d: &EffectDecl, errs: &mut Vec<Diagnostic>) -> Vec<OpInfo> {
    let path = AstPath::root(d.name.clone());
    let label = ULabel {
        name: d.name.clone(),
        args: (0..d.params.len() as u32).map(Ty::Gen).collect(),
    };
    let vars: Vec<SchemeVar> = d
        .params
        .iter()
        .map(|p| SchemeVar {
            name: p.clone(),
            first_order: false,
            sendable: false,
        })
        .collect();
    let lookup = |n: &str, k: VarKind| match k {
        VarKind::Type => d
            .params
            .iter()
            .position(|p| p == n)
            .map(|i| Ty::Gen(i as u32)),
        VarKind::Row => None,
    };
    let mut names: HashSet<&str> = HashSet::new();
    let mut ops: Vec<OpInfo> = Vec::new();
    for (i, o) in d.ops.iter().enumerate() {
        let opath = path.op(i);
        if !names.insert(&o.name) {
            errs.push(duplicate_def(&o.name, &opath));
            continue;
        }
        if env.builtins.contains_key(&o.name) {
            errs.push(
                Diagnostic::new(
                    "resolve.builtin_name",
                    format!("`{}` is a built-in", o.name),
                )
                .at_path(&opath)
                .hint("built-ins cannot be redefined; choose another name"),
            );
            continue;
        }
        if env.globals.contains_key(&o.name) || env.ops.contains_key(&o.name) {
            errs.push(duplicate_def(&o.name, &opath));
            continue;
        }
        let spath = opath.sig();
        if let Some(at) = written_effect(&o.sig, &spath) {
            errs.push(
                Diagnostic::new(
                    "type.misplaced_effect",
                    "an operation's type cannot have an effect row: its row is its effect's label",
                )
                .at_path(&at)
                .hint(
                    "drop the (! ...); arrows inside an operation's arguments or result may \
                     have any built-in effect",
                ),
            );
            continue;
        }
        let SType::Fun(args, res) = &o.sig else {
            errs.push(
                Diagnostic::new(
                    "parse.bad_form",
                    "not a valid operation: its type is not an arrow",
                )
                .at_path(&opath)
                .expected("(OP : (-> ARG ... RESULT))")
                .hint("an operation's type is an arrow, (-> ARG ... RESULT)"),
            );
            continue;
        };
        // Effects have no row parameters (H4): a parameter given as a data type's row argument
        // is a kind error, not an unbound row variable.
        if let Some((p, _)) = var_kinds(env, &o.sig)
            .into_iter()
            .find(|(v, k)| *k == VarKind::Row && d.params.contains(v))
        {
            errs.push(
                Diagnostic::new(
                    "type.kind_mismatch",
                    format!("effect parameter `{p}` is used as an effect row"),
                )
                .at_path(&spath)
                .hint("effect parameters are types, not rows"),
            );
            continue;
        }
        // Arrows written inside an operation's type have every built-in effect (U2), as data
        // fields do.
        let mut hole = || Ty::closed_row(Labels::ALL);
        let params: Result<Vec<Ty>, Diagnostic> = args
            .iter()
            .enumerate()
            .map(|(j, a)| convert_type(env, a, &lookup, &mut hole, &spath.arg(j)))
            .collect();
        let converted = params.and_then(|ps| {
            convert_type(env, res, &lookup, &mut hole, &spath.result()).map(|r| (ps, r))
        });
        let (params, result) = match converted {
            Ok(x) => x,
            Err(e) => {
                errs.push(e);
                continue;
            }
        };
        ops.push(OpInfo {
            name: o.name.clone(),
            scheme: scheme_of(&vars, &label, &params, &result),
            params,
            result,
        });
    }
    ops
}

/// The scheme of an operation of the effect `effect` (whose type parameters are named `params`)
/// with argument types `op_params` and result `result`, in terms of `Gen(i)` for parameter i
/// (H5). The store rebuilds stored effects with it.
pub fn op_scheme(effect: &str, params: &[String], op_params: &[Ty], result: &Ty) -> Scheme {
    let vars: Vec<SchemeVar> = params
        .iter()
        .map(|p| SchemeVar {
            name: p.clone(),
            first_order: false,
            sendable: false,
        })
        .collect();
    let label = ULabel {
        name: effect.to_string(),
        args: (0..params.len() as u32).map(Ty::Gen).collect(),
    };
    scheme_of(&vars, &label, op_params, result)
}

/// H5: `forall p… ρ1…ρ(n-1) ρ. A1 -[ρ1]-> … An -[E p… | ρ]-> R`, or `Unit -[E p… | ρ]-> R` with
/// no arguments. The row variables are numbered in order of first occurrence.
fn scheme_of(vars: &[SchemeVar], label: &ULabel, params: &[Ty], result: &Ty) -> Scheme {
    let args: Vec<Ty> = if params.is_empty() {
        vec![Ty::unit()]
    } else {
        params.to_vec()
    };
    let n = args.len() as u32;
    let rows = (0..n).map(|j| {
        let tail = Ty::RowGen(j);
        if j + 1 == n {
            Ty::open_row_with(Labels::EMPTY, vec![label.clone()], tail)
        } else {
            Ty::open_row(Labels::EMPTY, tail)
        }
    });
    let ty = args
        .into_iter()
        .zip(rows)
        .rev()
        .fold(result.clone(), |acc, (a, e)| Ty::arrow(a, e, acc));
    Scheme {
        vars: vars.to_vec(),
        rows: n,
        task_rows: vec![],
        ty,
    }
}

/// Where `t` has a `(! ROW T)`, if anywhere.
fn written_effect(t: &SType, path: &AstPath) -> Option<AstPath> {
    match t {
        SType::Eff(..) => Some(path.clone()),
        SType::Con(_, args) => args
            .iter()
            .enumerate()
            .find_map(|(i, a)| written_effect(a, &path.arg(i))),
        SType::Fun(args, r) => args
            .iter()
            .enumerate()
            .find_map(|(i, a)| written_effect(a, &path.arg(i)))
            .or_else(|| written_effect(r, &path.result())),
        SType::Forall(_, b) => written_effect(b, &path.body()),
        SType::Var(_) | SType::Row(_) => None,
    }
}

fn duplicate_type(name: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "resolve.duplicate_type",
        format!("type `{name}` is already defined"),
    )
    .at_path(path)
}

fn duplicate_def(name: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "resolve.duplicate_def",
        format!("`{name}` is already defined"),
    )
    .at_path(path)
}

enum Decl<'a> {
    Data(&'a DataDecl),
    Effect(&'a EffectDecl),
}

impl Decl<'_> {
    fn name(&self) -> &str {
        match self {
            Decl::Data(d) => &d.name,
            Decl::Effect(e) => &e.name,
        }
    }

    /// The names the declaration mentions: in type position (`Con`), and as row labels.
    fn mentions(&self) -> Mentions {
        let mut out = Mentions::default();
        match self {
            Decl::Data(d) => {
                for c in &d.ctors {
                    match c {
                        CtorDecl::Plain { fields, .. } => {
                            fields.iter().for_each(|f| type_names(f, true, &mut out))
                        }
                        CtorDecl::Gadt { sig, .. } => type_names(sig, true, &mut out),
                    }
                }
            }
            // A `!` in an operation's type is `type.misplaced_effect`; its labels make no edges, so
            // that error is the one reported.
            Decl::Effect(e) => e
                .ops
                .iter()
                .for_each(|o| type_names(&o.sig, false, &mut out)),
        }
        out
    }

    /// Whether `m` refers to this declaration with the right kind: a data type in type
    /// position, an effect as a row label. A name of the wrong kind makes no edge, so it is
    /// reported where it is used (`resolve.unknown_type`, `type.unknown_effect`), not as a cycle.
    fn mentioned_by(&self, m: &Mentions) -> bool {
        match self {
            Decl::Data(d) => m.types.contains(&d.name),
            Decl::Effect(e) => m.labels.contains(&e.name),
        }
    }
}

/// Names a declaration mentions, by position.
#[derive(Default)]
struct Mentions {
    /// Type constructor names (`Con`).
    types: BTreeSet<String>,
    /// User row label names.
    labels: BTreeSet<String>,
}

/// The type and effect names in `t`; with `eff_rows` false, the labels of `(! ROW T)` are left
/// out.
fn type_names(t: &SType, eff_rows: bool, out: &mut Mentions) {
    match t {
        SType::Var(_) => {}
        SType::Con(n, args) => {
            out.types.insert(n.clone());
            args.iter().for_each(|a| type_names(a, eff_rows, out));
        }
        SType::Fun(args, r) => {
            args.iter().for_each(|a| type_names(a, eff_rows, out));
            type_names(r, eff_rows, out);
        }
        SType::Forall(_, b) => type_names(b, eff_rows, out),
        SType::Eff(r, b) => {
            if eff_rows {
                row_names(r, eff_rows, out);
            }
            type_names(b, eff_rows, out);
        }
        SType::Row(r) => row_names(r, eff_rows, out),
    }
}

fn row_names(r: &alang_syntax::EffRow, eff_rows: bool, out: &mut Mentions) {
    for l in &r.labels {
        if let EffLabel::User(n, args) = l {
            out.labels.insert(n.clone());
            args.iter().for_each(|a| type_names(a, eff_rows, out));
        }
    }
}

/// Checks a batch's data and effect declarations and adds them to `env`, in one dependency order
/// (H4): an effect may use data types and other effects, but never reach itself, so each effect
/// is checked on its own once what it uses is known. Runs of data declarations between effects
/// are checked together, in source order, so a batch without effects is one `check_data_batch`.
pub(crate) fn check_type_decls(env: &mut Env, forms: &[TopLevel]) -> Vec<Diagnostic> {
    let mut errs = Vec::new();
    // A data type and an effect share the type namespace. Duplicates among data types are left
    // to `check_data_batch`; a clash that involves an effect is reported here, at the effect or
    // the later declaration, so the dependency graph below has one declaration per name.
    let mut decls: Vec<Decl> = Vec::new();
    for f in forms {
        let d = match f {
            TopLevel::Data(d) => Decl::Data(d),
            TopLevel::Effect(e) => Decl::Effect(e),
            TopLevel::Def(_) => continue,
        };
        let effect = matches!(d, Decl::Effect(_));
        let clash = decls
            .iter()
            .any(|o| o.name() == d.name() && (effect || matches!(o, Decl::Effect(_))))
            || (effect
                && (env.types.contains_key(d.name()) || env.effect_decls.contains_key(d.name())));
        if clash {
            errs.push(duplicate_type(d.name(), &AstPath::root(d.name())));
        } else {
            decls.push(d);
        }
    }
    if !decls.iter().any(|d| matches!(d, Decl::Effect(_))) {
        let datas: Vec<DataDecl> = decls
            .iter()
            .filter_map(|d| match d {
                Decl::Data(d) => Some((*d).clone()),
                Decl::Effect(_) => None,
            })
            .collect();
        errs.extend(check_data_batch(env, &datas));
        return errs;
    }

    let deps: Vec<Vec<usize>> = decls
        .iter()
        .map(|d| {
            let m = d.mentions();
            (0..decls.len())
                .filter(|&j| decls[j].mentioned_by(&m))
                .collect()
        })
        .collect();
    let datas_of = |ix: &[usize]| -> Vec<DataDecl> {
        let mut ix = ix.to_vec();
        ix.sort();
        ix.into_iter()
            .filter_map(|i| match decls[i] {
                Decl::Data(d) => Some(d.clone()),
                Decl::Effect(_) => None,
            })
            .collect()
    };
    let mut run: Vec<usize> = Vec::new();
    for scc in crate::program::sccs(&deps) {
        let effects: Vec<&EffectDecl> = scc
            .iter()
            .filter_map(|&i| match decls[i] {
                Decl::Effect(e) => Some(e),
                Decl::Data(_) => None,
            })
            .collect();
        if effects.is_empty() {
            run.extend(scc);
            continue;
        }
        if !run.is_empty() {
            errs.extend(check_data_batch(env, &datas_of(&run)));
            run.clear();
        }
        let recursive = scc.len() > 1 || deps[scc[0]].contains(&scc[0]);
        if !recursive {
            errs.extend(check_effect_batch(env, &[effects[0].clone()]));
            continue;
        }
        // The cycle is checked as if it were allowed, with each effect declared first (as data
        // types are), so nothing cascades: the only new error is the cycle itself.
        for e in &effects {
            check_head(e, &mut errs);
            register(env, e, vec![]);
        }
        errs.extend(check_data_batch(env, &datas_of(&scc)));
        for e in &effects {
            let ops = check_ops(env, e, &mut errs);
            register(env, e, ops);
        }
        let via: Vec<&str> = scc.iter().map(|&i| decls[i].name()).collect();
        for e in &effects {
            let others: Vec<&str> = via.iter().copied().filter(|n| *n != e.name).collect();
            let how = if others.is_empty() {
                "directly".to_string()
            } else {
                format!("through {}", others.join(", "))
            };
            errs.push(
                Diagnostic::new(
                    "type.recursive_effect",
                    format!("effect `{}` refers to itself {how}", e.name),
                )
                .at_path(&AstPath::root(e.name.clone()))
                .hint(
                    "effects cannot be recursive: an operation's types may not mention its own \
                     effect, even through data types or other effects",
                ),
            );
        }
    }
    if !run.is_empty() {
        errs.extend(check_data_batch(env, &datas_of(&run)));
    }
    // In source order: by the declaration each diagnostic's path starts at.
    let position = |d: &Diagnostic| {
        let root = d
            .path
            .as_deref()
            .unwrap_or("")
            .split('/')
            .next()
            .unwrap_or("");
        forms
            .iter()
            .position(|f| f.name() == root)
            .unwrap_or(usize::MAX)
    };
    errs.sort_by_key(position);
    errs
}
