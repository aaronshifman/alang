//! Checking batches of `data` declarations.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, CtorDecl, DataDecl, Diagnostic, EffLabel, EffRow};

use crate::annot::{Holes, VarKind, annotation, convert_type};
use crate::effects::Labels;
use crate::env::{BUILTIN_TYPES, CtorInfo, DataInfo, Env, OPAQUE_TYPES, TypeInfo, param_vars};
use crate::ty::{Scheme, SchemeVar, Ty};

/// Checks a batch of possibly mutually recursive declarations and adds them to `env`, returning
/// every error found. A declaration that has errors is still registered (minus its bad
/// constructors), so later references to it don't cascade into "unknown type" errors.
///
/// Mutates `env` even when it returns errors; a caller that needs all-or-nothing behavior must
/// check against a clone of `env`.
pub fn check_data_batch(env: &mut Env, decls: &[DataDecl]) -> Vec<Diagnostic> {
    let mut errs = Vec::new();

    // Pass 1: names and arities, so declarations in the batch can refer to each other.
    let mut accepted: Vec<&DataDecl> = Vec::new();
    for d in decls {
        let path = AstPath::root(d.name.clone());
        if env.types.contains_key(&d.name) || env.effect_decls.contains_key(&d.name) {
            errs.push(
                Diagnostic::new(
                    "resolve.duplicate_type",
                    format!("type `{}` is already defined", d.name),
                )
                .at_path(&path),
            );
            continue;
        }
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
        env.types.insert(
            d.name.clone(),
            TypeInfo::Data(DataInfo {
                name: d.name.clone(),
                params: d.params.clone(),
                row_params: vec![false; d.params.len()],
                ctors: vec![],
                first_order: true,
                negative: false,
                opaque: d.options.opaque,
                generate_via: d.options.generate_via.clone(),
                canonical_via: d.options.canonical_via.clone(),
                via_ctor: None,
            }),
        );
        accepted.push(d);
    }

    // Pass 2: parameter kinds (H10), over the whole batch.
    let bad_ctors = infer_kinds(env, &accepted, &mut errs);

    // Pass 3: constructors.
    for (di, d) in accepted.iter().enumerate() {
        let path = AstPath::root(d.name.clone());
        let row_params = env
            .data(&d.name)
            .map(|i| i.row_params.clone())
            .unwrap_or_default();
        let has_rows = row_params.contains(&true);
        let result_args = param_vars(&row_params);
        let result = Ty::Con(d.name.clone(), result_args.clone());
        let scheme_vars: Vec<SchemeVar> = d
            .params
            .iter()
            .zip(&row_params)
            .filter(|(_, row)| !**row)
            .map(|(p, _)| SchemeVar {
                name: p.clone(),
                first_order: false,
                sendable: false,
            })
            .collect();
        let n_rows = row_params.iter().filter(|r| **r).count() as u32;
        // A type parameter is `Gen` and a row parameter `RowGen`, each numbered among its kind.
        let lookup = |n: &str, k: VarKind| {
            let p = d.params.iter().position(|p| p == n)?;
            let row = row_params.get(p).copied().unwrap_or(false);
            let index = row_params[..p].iter().filter(|r| **r == row).count() as u32;
            match (k, row) {
                (VarKind::Type, false) => Some(Ty::Gen(index)),
                (VarKind::Row, true) => Some(Ty::RowGen(index)),
                _ => None,
            }
        };
        let mut ctors = Vec::new();
        for (i, c) in d.ctors.iter().enumerate() {
            let cpath = path.ctor(i);
            let name = match c {
                CtorDecl::Plain { name, .. } | CtorDecl::Gadt { name, .. } => name,
            };
            if bad_ctors.contains(&(di, i)) {
                continue;
            }
            if env.ctors.contains_key(name) {
                errs.push(
                    Diagnostic::new(
                        "resolve.duplicate_ctor",
                        format!("constructor `{name}` is already defined"),
                    )
                    .at_path(&cpath),
                );
                continue;
            }
            let (fields, result_args, scheme) = match c {
                CtorDecl::Plain { fields, .. } => {
                    let mut tys = Vec::new();
                    let mut ok = true;
                    for (j, f) in fields.iter().enumerate() {
                        // A field's arrow written without `!` may have any built-in effect
                        // (A5): data types have no row parameters.
                        let mut hole = || Ty::closed_row(Labels::ALL);
                        match convert_type(env, f, &lookup, &mut hole, &cpath.field(j)) {
                            Ok(t) => tys.push(t),
                            Err(e) => {
                                errs.push(e);
                                ok = false;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let scheme = Scheme {
                        vars: scheme_vars.clone(),
                        rows: n_rows,
                        task_rows: vec![],
                        ty: Ty::fun_n(tys.clone(), result.clone()),
                    };
                    (tys, result_args.clone(), scheme)
                }
                CtorDecl::Gadt { .. } if has_rows => {
                    errs.push(
                        Diagnostic::new(
                            "type.kind_mismatch",
                            format!(
                                "constructor `{name}` has a signature, but `{}` has a row parameter",
                                d.name
                            ),
                        )
                        .at_path(&cpath)
                        .hint("row parameters work with plain constructors only"),
                    );
                    continue;
                }
                CtorDecl::Gadt { sig, .. } => {
                    let spath = cpath.sig();
                    if let Some(e) = ctor_arrow_effect(sig, &spath) {
                        errs.push(e);
                        continue;
                    }
                    let s = match annotation(env, sig, &spath, Holes::Closed(Labels::ALL)) {
                        Ok(a) if a.rows.iter().any(Option::is_some) => {
                            errs.push(
                                Diagnostic::new(
                                    "type.kind_mismatch",
                                    "data constructors cannot be effect-polymorphic",
                                )
                                .at_path(&spath),
                            );
                            continue;
                        }
                        Ok(a) => a.scheme,
                        Err(e) => {
                            errs.push(e);
                            continue;
                        }
                    };
                    let mut fields = Vec::new();
                    let mut cur = s.ty.clone();
                    while let Ty::Fun(a, _, r) = cur {
                        fields.push(*a);
                        cur = *r;
                    }
                    match cur {
                        Ty::Con(n, args) if n == d.name && args.len() == d.params.len() => {
                            // The constructor's own arrows are pure (building a value runs
                            // nothing), as for a plain constructor; only fields keep `ALL`.
                            let ty = Ty::fun_n(fields.clone(), Ty::Con(n, args.clone()));
                            (fields, args, Scheme { ty, ..s })
                        }
                        _ => {
                            errs.push(
                                Diagnostic::new(
                                    "type.gadt_bad_result",
                                    format!("constructor `{name}` must construct a `{}`", d.name),
                                )
                                .at_path(&spath)
                                .hint(format!(
                                    "the signature's final result must be `{}` applied to {} type argument(s)",
                                    d.name,
                                    d.params.len()
                                )),
                            );
                            continue;
                        }
                    }
                }
            };
            let index = ctors.len();
            env.ctors.insert(name.clone(), (d.name.clone(), index));
            ctors.push(CtorInfo {
                name: name.clone(),
                type_name: d.name.clone(),
                index,
                fields,
                result: result_args,
                scheme,
            });
        }
        if let Some(TypeInfo::Data(info)) = env.types.get_mut(&d.name) {
            info.ctors = ctors;
        }
    }

    // Pass 4: first-order-ness, as a greatest fixpoint over the batch.
    let batch: Vec<String> = accepted.iter().map(|d| d.name.clone()).collect();
    compute_first_order(env, &batch);
    // Pass 5: negativity (derived, so a stored type gets the same flag when loaded).
    mark_negative(env, &batch);
    errs
}

fn compute_first_order(env: &mut Env, batch: &[String]) {
    loop {
        let mut changed = false;
        for name in batch {
            let still_fo = match env.data(name) {
                // A row parameter is only ever some function's row (H10).
                Some(d) if d.first_order && d.row_params.contains(&true) => false,
                Some(d) if d.first_order => d.ctors.iter().all(|c| {
                    !c.existentials().contains(&true)
                        && c.fields.iter().all(|f| field_first_order(env, f))
                }),
                _ => continue,
            };
            if !still_fo {
                if let Some(TypeInfo::Data(d)) = env.types.get_mut(name) {
                    d.first_order = false;
                }
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

/// Whether a field type contains no function, with data parameters assumed first-order.
/// `first_order` itself, never `con_structural`: a canonical-via type may hold a function,
/// and a type holding one does too (`heap_safe` relies on it).
fn field_first_order(env: &Env, t: &Ty) -> bool {
    match t {
        Ty::Fun(..) => false,
        Ty::Con(n, xs) => {
            !OPAQUE_TYPES.contains(&n.as_str())
                && env.data(n).is_none_or(|d| d.first_order)
                && xs.iter().all(|x| field_first_order(env, x))
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => true,
    }
}

/// A `!` on a GADT constructor signature's own arrows (building a value runs nothing, so
/// they are pure). Fields that are function types keep their rows (A5).
fn ctor_arrow_effect(sig: &SType, path: &AstPath) -> Option<Diagnostic> {
    let (mut t, mut path) = (sig, path.clone());
    while let SType::Forall(_, inner) = t {
        t = inner;
        path = path.body();
    }
    while let SType::Fun(_, res) = t {
        path = path.result();
        if let SType::Eff(..) = &**res {
            return Some(
                Diagnostic::new(
                    "type.misplaced_effect",
                    "a data constructor's arrows cannot have an effect row: building a value \
                     runs nothing",
                )
                .at_path(&path)
                .hint("drop the (! ...) around the constructor's result"),
            );
        }
        t = res;
    }
    None
}

/// The polarities a data type's parameter occurs at in its constructors' fields: (positive,
/// negative).
pub(crate) type Variance = (bool, bool);

/// Built-in type constructors' parameter variances, for the negativity check only. Every one is
/// covariant, mutable or shared cells (`Ref`, `Array`, `Chan`, `Mutex`) included, though a value
/// goes in and comes out: a knot through the heap needs a stored function, and reading one back
/// already has `div` (`Checker::decide_heap_reads`). An arrow inside a cell keeps its own
/// polarity, so `(Ref (-> N Int))` in `N` is still negative.
const BUILTIN_VARIANCE: Variance = (true, false);

/// Calls `on_con(name, negative)` for every type constructor occurring in `t`, and
/// `on_gen(i, negative)` for every `Gen(i)`, where `negative` says the occurrence is left of an
/// arrow an odd number of times. A data type's arguments are walked at the polarities its
/// parameters have (`variances`); a type missing from it counts as invariant.
fn occurrences(
    variances: &BTreeMap<String, Vec<Variance>>,
    t: &Ty,
    negative: bool,
    on: &mut dyn FnMut(Occurrence<'_>, bool),
) {
    match t {
        Ty::Gen(i) => on(Occurrence::Gen(*i), negative),
        Ty::Fun(a, e, r) => {
            occurrences(variances, a, !negative, on);
            occurrences(variances, e, negative, on);
            occurrences(variances, r, negative, on);
        }
        // A user label's arguments flow both ways (an operation takes and returns them), so
        // they count as invariant.
        Ty::Row(_, u, _) => {
            for x in u.iter().flat_map(|u| &u.args) {
                occurrences(variances, x, negative, on);
                occurrences(variances, x, !negative, on);
            }
        }
        Ty::Con(n, xs) => {
            on(Occurrence::Con(n), negative);
            for (i, x) in xs.iter().enumerate() {
                // A row argument (H10): its labels' arguments count both ways, whatever the
                // parameter's variance.
                if let Ty::Row(..) = x {
                    occurrences(variances, x, negative, on);
                    continue;
                }
                let (pos, neg) = match variances.get(n) {
                    Some(v) => v.get(i).copied().unwrap_or((true, true)),
                    None if BUILTIN_TYPES.iter().any(|(b, _)| b == n) => BUILTIN_VARIANCE,
                    None => (true, true),
                };
                if pos {
                    occurrences(variances, x, negative, on);
                }
                if neg {
                    occurrences(variances, x, !negative, on);
                }
            }
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => {}
    }
}

enum Occurrence<'a> {
    Gen(u32),
    Con(&'a str),
}

/// Whether a constructor is an ordinary one, whose scheme variables are exactly the data
/// type's parameters (so a field's `Gen(i)` is the i-th type parameter, `DataInfo::gen_param`).
fn plain_ctor(c: &CtorInfo, d: &DataInfo) -> bool {
    c.scheme.vars.len() == d.row_params.iter().filter(|r| !**r).count()
        && c.result == d.param_vars()
}

/// Every data type reachable from `names` (data types in `env`) through constructor fields.
fn reachable(env: &Env, names: &[String]) -> Vec<String> {
    let mut reach: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = names.to_vec();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(d) = env.data(&n) else { continue };
        reach.push(n.clone());
        for c in &d.ctors {
            for f in &c.fields {
                cons_of(f, &mut |m| {
                    if !seen.contains(m) {
                        todo.push(m.to_string());
                    }
                });
            }
        }
    }
    reach
}

/// The parameter variances of the data types `reach` (closed under constructor fields), a
/// least fixpoint. `fixed` gives types whose variances are taken as they are (any other
/// built-in type counts at `BUILTIN_VARIANCE`). A GADT's parameters (whose constructors
/// quantify their own variables) are invariant.
fn param_variances(
    env: &Env,
    reach: &[String],
    fixed: BTreeMap<String, Vec<Variance>>,
) -> BTreeMap<String, Vec<Variance>> {
    let mut variances = fixed;
    for n in reach {
        let d = env.data(n).expect("reachable types are data types");
        let gadt = d.ctors.iter().any(|c| !plain_ctor(c, d));
        variances.insert(n.clone(), vec![(gadt, gadt); d.params.len()]);
    }
    loop {
        let mut changed = false;
        for n in reach {
            let d = env.data(n).expect("reachable types are data types");
            let mut v = variances[n].clone();
            for c in d.ctors.iter().filter(|c| plain_ctor(c, d)) {
                for f in &c.fields {
                    occurrences(&variances, f, false, &mut |o, neg| {
                        if let Occurrence::Gen(i) = o
                            && let Some(slot) = d.gen_param(i).and_then(|p| v.get_mut(p))
                        {
                            if neg {
                                slot.1 = true;
                            } else {
                                slot.0 = true;
                            }
                        }
                    });
                }
            }
            if v != variances[n] {
                variances.insert(n.clone(), v);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    variances
}

/// The variances of the data type `name`'s parameters (positive, negative) for `strip_div`,
/// or None for a type that is not a data type. Stricter than the negativity check's: every
/// built-in type's parameters are invariant (a cell's contents go in and come out).
pub(crate) fn strip_variances(env: &Env, name: &str) -> Option<Vec<Variance>> {
    env.data(name)?;
    let fixed = BUILTIN_TYPES
        .iter()
        .map(|(n, arity)| (n.to_string(), vec![(true, true); *arity]))
        .collect();
    param_variances(env, &reachable(env, &[name.to_string()]), fixed).remove(name)
}

/// Sets `negative` on each of `names` (data types in `env`): a type of its own recursive group
/// (strongly connected component of the field-reference graph) occurs in a negative position in
/// one of its constructors' fields. Occurrences inside another type's arguments count at that
/// type's parameter variances (`param_variances`); a GADT's parameters (whose constructors
/// quantify their own variables) and unknown types are invariant.
pub fn mark_negative(env: &mut Env, names: &[String]) {
    let reach = reachable(env, names);
    let variances = param_variances(env, &reach, BTreeMap::new());

    // Recursive groups of the reachable types.
    let deps: Vec<Vec<usize>> = reach
        .iter()
        .map(|n| {
            let mut out = BTreeSet::new();
            for c in &env.data(n).expect("reachable types are data types").ctors {
                for f in &c.fields {
                    cons_of(f, &mut |m| {
                        if let Some(j) = reach.iter().position(|r| r == m) {
                            out.insert(j);
                        }
                    });
                }
            }
            out.into_iter().collect()
        })
        .collect();
    let mut group: Vec<usize> = vec![0; reach.len()];
    for (g, scc) in crate::program::sccs(&deps).into_iter().enumerate() {
        for i in scc {
            group[i] = g;
        }
    }

    for n in names {
        let Some(i) = reach.iter().position(|r| r == n) else {
            continue;
        };
        let d = env.data(n).expect("reachable types are data types");
        let mut negative = false;
        for c in &d.ctors {
            for f in &c.fields {
                occurrences(&variances, f, false, &mut |o, neg| {
                    if let Occurrence::Con(m) = o
                        && neg
                        && reach
                            .iter()
                            .position(|r| r == m)
                            .is_some_and(|j| group[j] == group[i])
                    {
                        negative = true;
                    }
                });
            }
        }
        if let Some(TypeInfo::Data(d)) = env.types.get_mut(n) {
            d.negative = negative;
        }
    }
}

/// Every type constructor name occurring in `t`.
fn cons_of(t: &Ty, on: &mut dyn FnMut(&str)) {
    match t {
        Ty::Con(n, xs) => {
            on(n);
            xs.iter().for_each(|x| cons_of(x, on));
        }
        Ty::Fun(a, e, r) => {
            cons_of(a, on);
            cons_of(e, on);
            cons_of(r, on);
        }
        Ty::Row(_, u, _) => u.iter().flat_map(|u| &u.args).for_each(|x| cons_of(x, on)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => {}
    }
}

/// One use of a data parameter in a constructor: which parameter, whether it is used as a row,
/// and where it is written.
struct Use {
    param: usize,
    row: bool,
    path: AstPath,
}

/// The most parameters a data type with a row parameter may have: its hashed form records which
/// are rows in a 32-bit mask (H10).
const MAX_ROW_PARAMS: usize = 32;

/// Infers the kind of every parameter of `decls` (already registered in `env`) and records it
/// in `DataInfo::row_params` (H10). A parameter is a row when it is used as one anywhere: as a
/// row tail, or as the argument of a type application at a row parameter's position (of this
/// batch, a fixpoint, or of a type already in `env`). Returns the constructors to skip,
/// `(declaration, constructor)`: those that use a parameter whose uses disagree, which is
/// reported once, at the first use that disagrees with the parameter's first use.
fn infer_kinds(
    env: &mut Env,
    decls: &[&DataDecl],
    errs: &mut Vec<Diagnostic>,
) -> HashSet<(usize, usize)> {
    let mut kinds: BTreeMap<String, Vec<bool>> = decls
        .iter()
        .map(|d| (d.name.clone(), vec![false; d.params.len()]))
        .collect();
    let uses_of = |kinds: &BTreeMap<String, Vec<bool>>, d: &DataDecl| -> Vec<Vec<Use>> {
        let row_at = |n: &str, i: usize| match kinds.get(n) {
            Some(k) => k.get(i).copied().unwrap_or(false),
            None => env
                .data(n)
                .and_then(|d| d.row_params.get(i).copied())
                .unwrap_or(false),
        };
        let path = AstPath::root(d.name.clone());
        d.ctors
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let mut w = Walk {
                    params: &d.params,
                    bound: Vec::new(),
                    row_at: &row_at,
                    out: Vec::new(),
                };
                let cpath = path.ctor(i);
                match c {
                    CtorDecl::Plain { fields, .. } => {
                        for (j, f) in fields.iter().enumerate() {
                            w.ty(f, &cpath.field(j));
                        }
                    }
                    CtorDecl::Gadt { sig, .. } => w.ty(sig, &cpath.sig()),
                }
                w.out
            })
            .collect()
    };
    loop {
        let mut changed = false;
        for d in decls {
            let rows: Vec<usize> = uses_of(&kinds, d)
                .into_iter()
                .flatten()
                .filter(|u| u.row)
                .map(|u| u.param)
                .collect();
            let k = kinds.get_mut(&d.name).expect("every declaration has kinds");
            for p in rows {
                if !k[p] {
                    k[p] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut bad = HashSet::new();
    for (di, d) in decls.iter().enumerate() {
        let path = AstPath::root(d.name.clone());
        let k = &kinds[&d.name];
        if let Some(p) = (MAX_ROW_PARAMS..k.len()).find(|p| k[*p]) {
            errs.push(
                Diagnostic::new(
                    "type.kind_mismatch",
                    format!(
                        "`{}` has {} parameters and parameter `{}` is a row: at most \
                         {MAX_ROW_PARAMS} parameters when one is a row",
                        d.name,
                        k.len(),
                        d.params[p]
                    ),
                )
                .at_path(&path.param(p))
                .hint("group parameters into a data type, or make the row an earlier parameter"),
            );
            bad.extend((0..d.ctors.len()).map(|c| (di, c)));
            continue;
        }
        let uses = uses_of(&kinds, d);
        for (p, name) in d.params.iter().enumerate() {
            let mut first: Option<bool> = None;
            let mut clash = false;
            for u in uses.iter().flatten().filter(|u| u.param == p) {
                match first {
                    None => first = Some(u.row),
                    Some(r) if r != u.row => {
                        let (now, before) = if u.row {
                            ("an effect row", "a type")
                        } else {
                            ("a type", "an effect row")
                        };
                        errs.push(
                            Diagnostic::new(
                                "type.kind_mismatch",
                                format!(
                                    "parameter `{name}` of `{}` is used as {now} here, but as \
                                     {before} before",
                                    d.name
                                ),
                            )
                            .at_path(&u.path)
                            .hint(
                                "a data parameter is either a type or an effect row; use \
                                 another parameter for the other",
                            ),
                        );
                        clash = true;
                        break;
                    }
                    Some(_) => {}
                }
            }
            if clash {
                for (c, us) in uses.iter().enumerate() {
                    if us.iter().any(|u| u.param == p) {
                        bad.insert((di, c));
                    }
                }
            }
        }
    }
    for (n, k) in kinds {
        if let Some(TypeInfo::Data(d)) = env.types.get_mut(&n) {
            d.row_params = k;
        }
    }
    bad
}

/// Collects the uses of a declaration's parameters in one written type.
struct Walk<'a> {
    params: &'a [String],
    /// Variables bound by a `forall` in a constructor's signature, which shadow parameters.
    bound: Vec<String>,
    /// Whether parameter `i` of the type named is a row.
    row_at: &'a dyn Fn(&str, usize) -> bool,
    out: Vec<Use>,
}

impl Walk<'_> {
    fn param(&self, v: &str) -> Option<usize> {
        if self.bound.iter().any(|b| b == v) {
            return None;
        }
        self.params.iter().position(|p| p == v)
    }

    fn push(&mut self, v: &str, row: bool, path: &AstPath) {
        if let Some(param) = self.param(v) {
            self.out.push(Use {
                param,
                row,
                path: path.clone(),
            });
        }
    }

    /// The paths match `convert_type`'s, so a clash is reported where conversion would be.
    fn ty(&mut self, t: &SType, path: &AstPath) {
        match t {
            SType::Var(v) => self.push(v, false, path),
            SType::Con(n, args) => {
                for (i, a) in args.iter().enumerate() {
                    match a {
                        SType::Var(v) if (self.row_at)(n, i) => self.push(v, true, &path.arg(i)),
                        _ => self.ty(a, &path.arg(i)),
                    }
                }
            }
            SType::Fun(args, res) => {
                for (i, a) in args.iter().enumerate() {
                    self.ty(a, &path.arg(i));
                }
                let rpath = path.result();
                match &**res {
                    SType::Eff(r, inner) => {
                        self.row(r, &rpath.child("row"));
                        self.ty(inner, &rpath.result());
                    }
                    other => self.ty(other, &rpath),
                }
            }
            SType::Forall(vs, body) => {
                let n = self.bound.len();
                self.bound.extend(vs.iter().cloned());
                self.ty(body, &path.body());
                self.bound.truncate(n);
            }
            SType::Eff(r, inner) => {
                self.row(r, &path.child("row"));
                self.ty(inner, &path.result());
            }
            SType::Row(r) => self.row(r, path),
        }
    }

    fn row(&mut self, r: &EffRow, path: &AstPath) {
        for (i, l) in r.labels.iter().enumerate() {
            if let EffLabel::User(_, args) = l {
                let lpath = path.indexed("label", i);
                for (j, a) in args.iter().enumerate() {
                    self.ty(a, &lpath.arg(j));
                }
            }
        }
        if let Some(v) = &r.tail {
            self.push(v, true, path);
        }
    }
}
