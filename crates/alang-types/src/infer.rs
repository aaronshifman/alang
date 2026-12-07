//! Bidirectional inference of expressions into typed Core.

use std::collections::{HashMap, HashSet};

use alang_syntax::{Arm, AstPath, Diagnostic, Expr, LetRec, Lit, Pattern, Type as SType};

use crate::annot::{VarKind, convert_type};
use crate::builtins::{TASK_ROWS, heap_read_var, split_spine};
use crate::core::{CPat, Core, CoreArm, LocalId, RecBinding};
use crate::effects::{Labels, RowLabels, cell_input, spine_labels};
use crate::env::Env;
use crate::env::OPAQUE_TYPES;
use crate::errors::{
    ctor_arity, duplicate_binding, duplicate_labels, effect_error, handle_label_conflict,
    let_names_itself, unify_error, unknown_name,
};
use crate::instance::Shape;
use crate::print::{Namer, type_text};
use crate::ty::{LocalMark, Scheme, TvId, Tvs, Ty, subst_scheme};
use crate::unify::UnifyError;

/// The binding a quantified type variable belongs to.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum Owner {
    Global(String),
    Local(LocalId),
}

/// A quantified unification variable or an annotation skolem.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum TvRef {
    Var(TvId),
    Skolem(u32),
}

pub(crate) fn tv_ref(t: &Ty) -> TvRef {
    match t {
        Ty::Var(v) => TvRef::Var(*v),
        Ty::Skolem(id, _) => TvRef::Skolem(*id),
        other => panic!("not a type parameter: {other:?}"),
    }
}

/// A use of a polymorphic binding from the current batch. Its instantiation is re-checked once
/// first-order flags are final.
#[derive(Debug, Clone)]
pub(crate) struct Use {
    /// The definition the use occurs in.
    pub def: String,
    pub owner: Owner,
    pub inst: Vec<Ty>,
    /// The fresh row variables, one per `RowGen` of the owner's scheme.
    pub rows: Vec<Ty>,
    pub path: AstPath,
}

/// An instantiation of a heap-read built-in (`HEAP_READS`), decided once its element type is
/// known (`Checker::decide_heap_reads`).
#[derive(Debug, Clone)]
pub(crate) struct HeapRead {
    pub builtin: String,
    /// The instantiated (opened) row of the built-in's innermost arrow: its call's effects.
    pub row: Ty,
    /// The instantiated type of the value read.
    pub elem: Ty,
    pub path: AstPath,
}

struct LocalBinding {
    name: String,
    id: LocalId,
    stage: u32,
}

pub(crate) struct Checker<'e> {
    pub env: &'e Env,
    pub tvs: Tvs,
    pub level: u32,
    /// The definition currently being checked (recorded on `Use`s).
    pub current_def: String,
    /// The level the current definition's body is checked at (`enter_def`): a named
    /// hole's shared variable lives there, so a `let` inside cannot generalize it (TH1).
    pub def_level: u32,
    locals: Vec<LocalBinding>,
    /// The scheme of every local, indexed by `LocalId`.
    pub local_schemes: Vec<Scheme>,
    /// The source name of each local, parallel to `local_schemes`, for diagnostics.
    pub local_names: Vec<String>,
    /// Schemes of the current batch's definitions.
    pub batch: HashMap<String, Scheme>,
    /// Quantified variables and skolems → (owner, index in the owner's scheme).
    pub owners: HashMap<TvRef, Vec<(Owner, u32)>>,
    /// Quantified row variables and annotation row skolems → (owner, `RowGen` index): where a
    /// task-row flag found late goes (H9).
    pub row_owners: HashMap<TvRef, Vec<(Owner, u32)>>,
    pub uses: Vec<Use>,
    /// Variables usable in `the`: the enclosing definition annotation's skolems, type and row.
    pub scoped_tyvars: Vec<(String, Ty, VarKind)>,
    /// The current quotation stage: `quote` adds one, `splice` subtracts one.
    pub stage: u32,
    /// Set by `check_program` just before checking a definition body: a `splice` at stage 0 is
    /// allowed only as that whole body. Consumed by the first `synth` call.
    pub top_splice: bool,
    /// The stage and level of each enclosing match arm whose pattern added local type
    /// equations (and of a watched body under an assumed instance, D1.5).
    pub refined_stages: Vec<(u32, u32)>,
    /// The current context row: what evaluating the expression being checked may do. Every call
    /// unifies the callee's latent row with it; a lambda body gets its own.
    pub eff: Ty,
    /// The context rows of enclosing stages, innermost last: `quote` pushes, `splice` pops.
    outer_effs: Vec<Ty>,
    /// Evaluation rows of the current group's definitions, still being inferred (A6).
    pub eval_rows: HashMap<String, Ty>,
    /// The batch's assumed definitions that read a function from the heap themselves, as
    /// `Env::heap_readers` (their claims remove nothing).
    pub heap_readers: HashSet<String>,
    /// References to members of the current group, each with the row it requires to
    /// hold the member's evaluation labels, which `close_group` adds once they are known.
    pub group_refs: Vec<(Ty, String, AstPath)>,
    /// Uses of group members whose context held a user label (H39): the use's innermost
    /// arrow's row is `[labels then | copy]`. `close_group` makes the copy include the tail's
    /// final labels, and adds the copy's builtins back to the tail, so only user labels of
    /// the use's context (a `handle` around the call) stay out of the member's own row.
    /// `(member's tail, copy, path)`.
    pub latent_refs: Vec<(Ty, Ty, AstPath)>,
    /// Evaluation labels of finished definitions of this batch (A6).
    pub effects_done: HashMap<String, Labels>,
    /// Paths (as text) of references that may not terminate: each adds `div` (`total.rs`).
    pub div_sites: HashSet<String>,
    /// The locals bound by a `letrec` group with a non-structural reference (LR1): a refused call
    /// to one says why it has `div`. `LocalId`s are never reused, so this is never cleared.
    pub letrec_locals: HashSet<LocalId>,
    /// The row that owns a `letrec` group's `div` (LR1): the body row of the innermost `fn` on
    /// the definition's result spine (`spine_fns`) around the expression being checked, or the
    /// row the definition's body was started with (`begin_body`); a quote's body is one too.
    owner_eff: Option<Ty>,
    /// The owners' `div`s still to add, from `owner_div`: `(owner, member, reference)`.
    owner_divs: Vec<(Ty, String, AstPath)>,
    /// The `owner_eff`s of enclosing stages, as `outer_effs`.
    outer_owners: Vec<Option<Ty>>,
    /// The current definition's `spine_fns`, and those of the quotes in it so far.
    spine_fns: HashSet<String>,
    /// The members of the `letrec` groups whose values are being checked: a reference to one
    /// of them is inside its own group.
    in_group: HashSet<LocalId>,
    /// The parameter count of each batch definition whose body is a syntactic lambda (at least
    /// one). A use refreshes the rows of its partial applications, which are pure.
    pub lambda_arity: HashMap<String, usize>,
    /// Batch definitions that are not syntactic values and had row variables closed to `[]`
    /// (A9): an effect mismatch in an argument passed to one says why its rows are fixed.
    pub closed_rows: HashSet<String>,
    /// Heap reads not decided yet.
    pub heap_reads: Vec<HeapRead>,
    /// A lambda a caller wants to know about (`check_program_watching`).
    pub watch: Option<Watch>,
    /// Each `handle`'s body row, with its effect, path and definition, still to be checked for
    /// one label per name once the context has grown (`check_handle_rows`).
    pub handle_rows: Vec<HandleRow>,
    /// Every hole met so far (TH1), for `holes::reports`.
    pub holes: Vec<crate::holes::HoleSite>,
    /// The type of each named hole of the definition being checked, by name (`enter_def`
    /// clears it).
    pub named_holes: HashMap<String, Ty>,
    /// The batch definitions each definition refers to (TH1: a fill that calls one joins its
    /// recursion).
    pub batch_refs: HashMap<String, HashSet<String>>,
    /// The batch definitions with a type annotation (TH1: an unannotated one is no fill in its
    /// own body, as its type is still being inferred).
    pub annotated: HashSet<String>,
    /// The `letrec`-bound locals whose group's values are being checked (TH1: a fill there
    /// calling one recurses).
    pub letrec_open: HashSet<LocalId>,
}

/// The lambda at path `at`, and once it is checked: the definition it is in, its type and its
/// body's row. `held` are the paused frame's visible locals (D1.5); `instance` and `clashes`
/// what `assume_instance` made of them.
pub(crate) struct Watch {
    pub at: AstPath,
    pub found: Option<(String, Ty, Ty)>,
    pub held: Vec<(String, Shape<String>)>,
    pub instance: Vec<(String, String)>,
    /// The `instance` as the skolems assumed and their (ground) types.
    pub assumed: Vec<(u32, Ty)>,
    pub clashes: Vec<String>,
}

pub(crate) struct HandleRow {
    pub row: Ty,
    pub effect: String,
    pub path: AstPath,
    pub def: String,
}

pub(crate) fn lit_ty(l: &Lit) -> Ty {
    match l {
        Lit::Int(_) => Ty::int(),
        Lit::Float(_) => Ty::float(),
        Lit::Str(_) => Ty::string(),
        Lit::Char(_) => Ty::char(),
        Lit::Bytes(_) => Ty::bytes(),
        Lit::Bool(_) => Ty::bool(),
        Lit::Unit => Ty::unit(),
    }
}

#[inline(never)]
fn same_hole_hint(d: Diagnostic) -> Diagnostic {
    if d.code == "type.mismatch" {
        d.hint("holes with the same name are the same hole, so they need the same type: rename one")
    } else {
        d
    }
}

#[inline(never)]
fn hole_in_quote(h: &alang_syntax::Hole, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "type.hole_in_quote",
        format!("hole `{}` is inside a quote", h.label()),
    )
    .at_path(path)
    .hint("holes go in code that runs, not in quoted code: fill it, or move it out of the quote")
}

/// `Checker::heap_safe`, in any store (TH1's candidate trials use their own).
pub(crate) fn heap_safe(env: &Env, tvs: &Tvs, t: &Ty) -> bool {
    match &*tvs.head(t) {
        Ty::Var(_) | Ty::Skolem(..) => false,
        Ty::Fun(..) => false,
        Ty::Con(n, xs) => {
            let con =
                OPAQUE_TYPES.contains(&n.as_str()) || env.data(n).is_none_or(|d| d.first_order);
            con && xs.iter().all(|x| heap_safe(env, tvs, x))
        }
        Ty::Row(..) | Ty::RowGen(_) => true,
        Ty::Gen(_) => unreachable!("Gen outside a scheme"),
    }
}

/// Syntactic values: the expressions whose types may be generalized (the value restriction).
pub(crate) fn is_value(e: &Expr) -> bool {
    match e {
        Expr::Lit(_) | Expr::Var(_) | Expr::Fn(..) | Expr::Quote(_) | Expr::Hole(_) => true,
        Expr::Ctor(_, args) => args.iter().all(is_value),
        Expr::The(_, e) => is_value(e),
        // Binding lambdas has no effect (LR1 AM5).
        Expr::LetRec(lr) => is_value(&lr.body),
        _ => false,
    }
}

impl<'e> Checker<'e> {
    pub fn new(env: &'e Env) -> Self {
        let mut tvs = Tvs::new();
        let eff = tvs.fresh_row(0);
        Checker {
            env,
            tvs,
            level: 0,
            current_def: String::new(),
            def_level: 0,
            locals: Vec::new(),
            local_schemes: Vec::new(),
            local_names: Vec::new(),
            batch: HashMap::new(),
            owners: HashMap::new(),
            row_owners: HashMap::new(),
            uses: Vec::new(),
            scoped_tyvars: Vec::new(),
            stage: 0,
            top_splice: false,
            refined_stages: Vec::new(),
            eff,
            outer_effs: Vec::new(),
            eval_rows: HashMap::new(),
            heap_readers: HashSet::new(),
            group_refs: Vec::new(),
            latent_refs: Vec::new(),
            effects_done: HashMap::new(),
            div_sites: HashSet::new(),
            letrec_locals: HashSet::new(),
            owner_eff: None,
            outer_owners: Vec::new(),
            owner_divs: Vec::new(),
            spine_fns: HashSet::new(),
            in_group: HashSet::new(),
            lambda_arity: HashMap::new(),
            closed_rows: HashSet::new(),
            heap_reads: Vec::new(),
            watch: None,
            handle_rows: Vec::new(),
            holes: Vec::new(),
            named_holes: HashMap::new(),
            batch_refs: HashMap::new(),
            annotated: HashSet::new(),
            letrec_open: HashSet::new(),
        }
    }

    /// Requires the context to allow `row`'s effects. This asks for inclusion, not equality:
    /// a row `[L1 | t]` whose tail is the context's own rigid tail (`[L2 | t]`) is allowed when
    /// `L1 ⊆ L2`, with nothing bound (unifying would need `t = [L2 \ L1 | t]`). Every other
    /// shape is unified, which binds flexible tails and reports a label the context lacks.
    /// Only effects that *happen* here come through this; rows inside types stay invariant.
    pub(crate) fn unify_effect(&mut self, row: &Ty, path: &AstPath) -> Result<(), Diagnostic> {
        let ctx = self.eff.clone();
        if let ((l1, u1, Some(Ty::Skolem(a, _))), (l2, u2, Some(Ty::Skolem(b, _)))) =
            (self.tvs.row_parts(row), self.tvs.row_parts(&ctx))
            && a == b
        {
            let (r1, r2) = (RowLabels::new(l1, u1), RowLabels::new(l2, u2));
            if r2.contains(&r1) {
                // The common user labels' arguments must agree (one label per name, H2).
                let env = self.env;
                let common = self
                    .tvs
                    .merge_duplicates(env, r1.user)
                    .and_then(|u1| Ok((u1, self.tvs.merge_duplicates(env, r2.user)?)))
                    .and_then(|(u1, u2)| self.tvs.unify_common(env, &u1, &u2));
                return common.map_err(|e| effect_error(&self.tvs, &ctx, row, e, path));
            }
        }
        self.tvs
            .unify(self.env, &ctx, row)
            .map_err(|e| effect_error(&self.tvs, &ctx, row, e, path))
    }

    /// Starts checking a definition's (or an expression's) body `e` at `path`, in the current
    /// context row: the row that owns its `letrec` groups' `div` until a spine lambda's body.
    pub fn begin_body(&mut self, e: &Expr, path: &AstPath) {
        self.owner_eff = Some(self.eff.clone());
        self.spine_fns = crate::total::spine_fns(e, path);
        self.owner_divs.clear();
    }

    /// Requires the context to allow `labels` (and anything else).
    pub fn add_labels(&mut self, labels: Labels, path: &AstPath) -> Result<(), Diagnostic> {
        if labels.is_empty() {
            return Ok(());
        }
        let row = Ty::open_row(labels, self.tvs.fresh_row(self.level));
        self.unify_effect(&row, path)
    }

    /// A reference, from outside its group, to the member `name` of a `letrec` group that may
    /// recurse forever (LR1): the owner (`owner_eff`) gets `div`, as a top-level definition's
    /// own row does, and `assume-total` does not cover a local group. Since `strip_div` passes an
    /// argument's `div` on, this is a second line of defence against a callee absorbing it.
    /// Applied by `finish_body`, so a refused call into the group is reported at the call first.
    /// Every such reference counts, a bare one too: a member's own arrow may have lost its `div`
    /// to an absorbing callee inside the group, so returning the member (or a closure over it)
    /// costs the owner `div`, an evaluation `div` for a value definition.
    fn owner_div(&mut self, name: &str, path: &AstPath) {
        if let Some(owner) = self.owner_eff.clone() {
            self.owner_divs
                .push((owner, name.to_string(), path.clone()));
        }
    }

    /// Ends a body started by `begin_body`: adds the owners' `div` (`owner_div`).
    pub fn finish_body(&mut self) -> Result<(), Diagnostic> {
        for (owner, name, path) in std::mem::take(&mut self.owner_divs) {
            let ctx = std::mem::replace(&mut self.eff, owner);
            let row = Ty::open_row(Labels::DIV, self.tvs.fresh_row(self.level));
            let r = self
                .unify_effect(&row, &path)
                .map_err(|d| self.explain_div(Some(letrec_div_why(&name)), &row, d));
            self.eff = ctx;
            r?;
        }
        Ok(())
    }

    /// A use of the group member `name` (a lambda with `lambda_arity`), at the type `ty` (H39).
    /// When the context at the use holds a user label (the use is under a `handle`, or in code
    /// that performs a user effect), the innermost arrow's row becomes `[its labels | copy]`,
    /// where `copy` is a fresh pinned row that `close_group` makes include the row's flexible
    /// tail, and whose builtin labels it adds back to that tail. So builtins are shared as
    /// before, and only the user labels of the use's context stay out of the member's row: a
    /// `handle` around a recursive call must not make the member perform its label. Including
    /// is subsumption on a latent row, which is covariant. With no user label in the context
    /// (every V3 program), or a closed or rigid row, the row is shared exactly as before.
    fn copy_latent_row(&mut self, name: &str, ty: Ty, path: &AstPath) -> Ty {
        let Some(&arity) = self.lambda_arity.get(name) else {
            return ty;
        };
        if !self.eval_rows.contains_key(name) || self.tvs.row_parts(&self.eff).1.is_empty() {
            return ty;
        }
        let Some(row) = self.tvs.spine_row(&ty, arity - 1) else {
            return ty;
        };
        let (labels, user, tail) = self.tvs.row_parts(&row);
        let Some(tail @ Ty::Var(_)) = tail else {
            return ty;
        };
        let copy = self.tvs.fresh_row(self.level);
        if let Ty::Var(c) = &copy {
            self.tvs.pin(*c);
        }
        let with = Ty::open_row_with(labels, user, copy.clone());
        let ty = self
            .tvs
            .replace_spine_row(&ty, arity - 1, &with)
            .expect("the spine was walked above");
        self.latent_refs.push((tail, copy, path.clone()));
        ty
    }

    /// Evaluation effects of a reference to the global `name` (A6).
    fn global_effects(&mut self, name: &str, path: &AstPath) -> Result<(), Diagnostic> {
        // A member of the current group, whose labels are not known yet. Sharing its row would
        // make a cycle through the member (`(def g (... (fn () g)))`), so the context's
        // flexible tail is pinned instead (H37: never generalized within the group, so every
        // copy shares it), and `close_group` adds the member's labels to the context. Pinning
        // keeps levels, so a user label's arguments in the context stay generalizable. Value
        // members count too: forcing one can force an effectful CAF of the group (`(def x w)`).
        // Only labels are copied, and a lambda's evaluation row is not its latent row (its body
        // runs under the arrow's own row), so this never ties a function's latent row to its
        // callers.
        if self.eval_rows.contains_key(name) {
            if let Some(Ty::Var(v)) = self.tvs.row_parts(&self.eff).2 {
                self.tvs.pin(v);
            }
            self.group_refs
                .push((self.eff.clone(), name.to_string(), path.clone()));
            return Ok(());
        }
        let labels = self.known_eval_labels(name).unwrap_or(Labels::EMPTY);
        self.add_labels(labels, path)
    }

    /// What evaluating the global `name` does, once known: a finished definition of this
    /// batch's, or a stored one's. A member of the group being checked has none yet (its
    /// `eval_rows` entry is still being inferred).
    pub(crate) fn known_eval_labels(&self, name: &str) -> Option<Labels> {
        self.effects_done
            .get(name)
            .or_else(|| self.env.effects.get(name))
            .copied()
    }

    /// Decides the pending heap reads whose rows are about to be generalized (their tail is an
    /// unbound row variable deeper than `level`), or all of them (`level` = None). A read of a
    /// value that may hold a function (it holds one, or is a type variable, which may become
    /// one) has `div`. Deciding before generalization means every
    /// instantiation of the enclosing binding sees it; the rest wait, as their element types
    /// may still be determined.
    pub fn decide_heap_reads(&mut self, level: Option<u32>) -> Vec<Diagnostic> {
        let reads = std::mem::take(&mut self.heap_reads);
        let mut errs = Vec::new();
        for r in reads {
            let tail = self.tvs.row_parts(&r.row).2;
            let tail_level = match &tail {
                Some(Ty::Var(v)) => Some(self.tvs.gen_level(*v)),
                _ => None,
            };
            if let Some(l) = level
                && tail_level.is_none_or(|t| t <= l)
            {
                self.heap_reads.push(r);
                continue;
            }
            if self.heap_safe(&r.elem) {
                continue;
            }
            let div = Ty::open_row(Labels::DIV, self.tvs.fresh_row(tail_level.unwrap_or(0)));
            if let Err(e) = self.tvs.unify(self.env, &r.row, &div) {
                let elem = type_text(&self.tvs.to_surface(&r.elem, &mut Namer::new()));
                errs.push(effect_error(&self.tvs, &r.row, &div, e, &r.path).hint(format!(
                    "`{}` here reads a {elem} from mutable or shared storage; calling a function read from a Ref, Array, Chan, Mutex or Task may recurse forever (through the storage), so the read has `div`; add div to the row, or add (assume-total NAME)",
                    r.builtin
                )));
            }
        }
        errs
    }

    /// One label per name in each recorded `handle` body row (H2): a label the context gained
    /// after the `handle` was checked (code after it, or a clause) must agree with the handled
    /// one, as it would have had to if it came first. A failing row is reported once, and
    /// forgotten; with `all` false, only the first failure is returned. Only the rows recorded
    /// from index `from` on are checked. Each failure comes with the definition it is in.
    pub fn check_handle_rows(&mut self, from: usize, all: bool) -> Vec<(String, Diagnostic)> {
        let env = self.env;
        let mut errs = Vec::new();
        let mut i = from;
        while i < self.handle_rows.len() {
            let user = self.tvs.row_parts(&self.handle_rows[i].row).1;
            match self.tvs.merge_duplicates(env, user) {
                Ok(_) => i += 1,
                Err(e) => {
                    let h = self.handle_rows.remove(i);
                    let d = handle_label_conflict(&self.tvs, &h.effect, e, &h.path);
                    errs.push((h.def, d));
                    if !all {
                        break;
                    }
                }
            }
        }
        errs
    }

    /// Whether `t` holds no function, even inside a data type. A type variable or skolem may
    /// be one: its first-order flag only means eq, compare, hash and show work on it, and a
    /// canonical-via type that holds a function has that. Opaque handles (`Chan`, `Task`,
    /// ...) are looked through to their arguments; a heap read of a handle reads no function.
    fn heap_safe(&self, t: &Ty) -> bool {
        heap_safe(self.env, &self.tvs, t)
    }

    /// How many locals are in scope; pass it to `truncate_locals` to leave a scope.
    pub(crate) fn locals_mark(&self) -> usize {
        self.locals.len()
    }

    pub(crate) fn truncate_locals(&mut self, mark: usize) {
        self.locals.truncate(mark);
    }

    pub(crate) fn new_local(&mut self, name: &str, scheme: Scheme) -> LocalId {
        let id = self.local_schemes.len() as LocalId;
        self.local_schemes.push(scheme);
        self.local_names.push(name.to_string());
        self.locals.push(LocalBinding {
            name: name.to_string(),
            id,
            stage: self.stage,
        });
        id
    }

    pub fn unify_at(
        &mut self,
        expected: &Ty,
        actual: &Ty,
        path: &AstPath,
    ) -> Result<(), Diagnostic> {
        self.tvs
            .unify(self.env, expected, actual)
            .map_err(|e| unify_error(&self.tvs, expected, actual, e, path))
    }

    /// Records the owner of each type parameter of a generalized binding.
    pub fn record_owners(&mut self, owner: Owner, tparams: &[Ty]) {
        for (i, t) in tparams.iter().enumerate() {
            self.owners
                .entry(tv_ref(t))
                .or_default()
                .push((owner.clone(), i as u32));
        }
    }

    /// Instantiates `spawn`, `timeout` or `race` with each thunk row apart from the call's row
    /// and linked to it (H23): the thunk's effects reach the caller, but the caller's user
    /// effects don't reach the thunk.
    fn instantiate_task_builtin(
        &mut self,
        scheme: &Scheme,
        name: &str,
        path: &AstPath,
    ) -> (Ty, Vec<Ty>) {
        let mut split = scheme.clone();
        for &j in &scheme.task_rows {
            split.ty = split_spine(&split.ty, j, split.rows);
            split.rows += 1;
        }
        let (ty, inst, rows) = self.tvs.instantiate_with_rows(&split, self.level, name);
        for (i, &j) in scheme.task_rows.iter().enumerate() {
            let Ty::Var(task) = rows[j as usize] else {
                unreachable!("a fresh row is a variable")
            };
            let call = rows[scheme.rows as usize + i].clone();
            self.tvs.link(task, call, path.clone());
        }
        (ty, inst)
    }

    /// Records the owner of each quantified row of a generalized binding (H9).
    pub fn record_row_owners(&mut self, owner: Owner, rows: &[Ty]) {
        for (j, t) in rows.iter().enumerate() {
            self.row_owners
                .entry(tv_ref(t))
                .or_default()
                .push((owner.clone(), j as u32));
        }
    }

    fn record_use(&mut self, owner: Owner, inst: &[Ty], rows: Vec<Ty>, path: &AstPath) {
        if !inst.is_empty() || !rows.is_empty() {
            self.uses.push(Use {
                def: self.current_def.clone(),
                owner,
                inst: inst.to_vec(),
                rows,
                path: path.clone(),
            });
        }
    }

    fn lookup(&mut self, name: &str, path: &AstPath) -> Result<(Core, Ty), Diagnostic> {
        let env = self.env;
        if let Some((id, stage)) = self
            .locals
            .iter()
            .rev()
            .find(|b| b.name == name)
            .map(|b| (b.id, b.stage))
        {
            if stage < self.stage {
                return Err(Diagnostic::new(
                    "type.stage_mismatch",
                    format!("`{name}` is bound outside this quote, so it cannot be used inside it"),
                )
                .at_path(path)
                .hint("use it inside (splice ...) as Code, or pass it in as a (Code ...) value"));
            }
            if stage > self.stage {
                return Err(Diagnostic::new(
                    "type.stage_mismatch",
                    format!(
                        "`{name}` is bound inside the quote, so it cannot be used by a splice, \
                         which runs when the quote is built"
                    ),
                )
                .at_path(path)
                .hint("use it in the quoted code outside the splice, or compute the value the splice needs before the quote"));
            }
            let scheme = self.local_schemes[id as usize].clone();
            let (ty, inst, rows) = self.tvs.instantiate_with_rows(&scheme, self.level, name);
            self.record_use(Owner::Local(id), &inst, rows, path);
            if self.div_sites.contains(&path.to_string()) {
                self.add_labels(Labels::DIV, path).map_err(|d| {
                    d.hint("this reference to a letrec function may recurse forever (it is not a call on a strict subterm of a parameter), so it has `div`; recurse structurally, or move the function to a top-level definition to claim (assume-total NAME)")
                })?;
            }
            if self.letrec_locals.contains(&id) && !self.in_group.contains(&id) {
                self.owner_div(name, path);
            }
            return Ok((Core::Local { id, inst }, ty));
        }
        if let Some(scheme) = self.batch.get(name).cloned() {
            match self.batch_refs.get_mut(&self.current_def) {
                Some(refs) => {
                    refs.insert(name.to_string());
                }
                None => {
                    let refs = HashSet::from([name.to_string()]);
                    self.batch_refs.insert(self.current_def.clone(), refs);
                }
            }
            let (ty, inst, rows) = self.tvs.instantiate_with_rows(&scheme, self.level, name);
            let arity = self.lambda_arity.get(name).copied().unwrap_or(1);
            // Sound because applying an n-parameter lambda to fewer than n arguments only builds
            // a closure, so its outer arrows' rows are pure and each use may pick fresh ones.
            let ty = self.tvs.refresh_spine(&ty, arity - 1, self.level);
            let ty = self.copy_latent_row(name, ty, path);
            self.record_use(Owner::Global(name.to_string()), &inst, rows, path);
            if self.div_sites.contains(&path.to_string()) {
                self.add_labels(Labels::DIV, path).map_err(|d| {
                    d.hint("this reference may recurse forever (it is not a call on a strict subterm of a parameter), so it has `div`; recurse structurally, drop `!` from the annotation, or add (assume-total NAME)")
                })?;
            }
            self.global_effects(name, path)?;
            return Ok((
                Core::Global {
                    name: name.to_string(),
                    inst,
                },
                ty,
            ));
        }
        if let Some(scheme) = env.globals.get(name) {
            let (ty, inst) = self.tvs.instantiate_from(scheme, self.level, name);
            self.global_effects(name, path)?;
            return Ok((
                Core::Global {
                    name: name.to_string(),
                    inst,
                },
                ty,
            ));
        }
        if let Some((effect, index)) = env.op(name) {
            // An operation is a value: referring to it performs nothing (H5).
            let scheme = &effect.ops[index].scheme;
            let (ty, inst) = self.tvs.instantiate_from(scheme, self.level, name);
            return Ok((
                Core::Op {
                    effect: effect.name.clone(),
                    index,
                    inst,
                },
                ty,
            ));
        }
        if let Some(scheme) = env.builtins.get(name) {
            let (ty, inst) = if TASK_ROWS.iter().any(|(n, _)| *n == name) {
                self.instantiate_task_builtin(scheme, name, path)
            } else {
                self.tvs.instantiate_from(scheme, self.level, name)
            };
            if let Some(i) = heap_read_var(name, scheme) {
                let mut row = None;
                let mut cur = &ty;
                while let Ty::Fun(_, e, r) = cur {
                    row = Some((**e).clone());
                    cur = r;
                }
                self.heap_reads.push(HeapRead {
                    builtin: name.to_string(),
                    row: row.expect("a heap read is a function"),
                    elem: inst[i].clone(),
                    path: path.clone(),
                });
            }
            return Ok((
                Core::Builtin {
                    name: name.to_string(),
                    inst,
                },
                ty,
            ));
        }
        let candidates: Vec<&str> = self
            .locals
            .iter()
            .map(|b| b.name.as_str())
            .chain(self.batch.keys().map(String::as_str))
            .chain(env.globals.keys().map(String::as_str))
            .chain(env.ops.keys().map(String::as_str))
            .chain(env.builtins.keys().map(String::as_str))
            .collect();
        Err(unknown_name(
            "resolve.unknown_var",
            "variable",
            name,
            candidates,
            path,
        ))
    }

    /// Infers `e` (`expected` = None) or checks it against `expected`. Returns the Core and the
    /// expression's type, which in checking mode has been unified with `expected`.
    pub fn synth(
        &mut self,
        e: &Expr,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let top_splice = std::mem::take(&mut self.top_splice);
        match e {
            Expr::Lit(l) => self.done(Core::Lit(l.clone()), lit_ty(l), expected, path),
            Expr::Hole(h) => {
                let (c, t) = self.hole(h, path)?;
                // A named hole's type is shared: a clash is with one of its other occurrences.
                self.done(c, t, expected, path).map_err(|d| {
                    if h.name.is_some() {
                        same_hole_hint(d)
                    } else {
                        d
                    }
                })
            }
            Expr::Var(n) => {
                let (c, t) = self.lookup(n, path)?;
                self.done(c, t, expected, path)
            }
            Expr::Ctor(n, args) => {
                let (c, t) = self.ctor_app(n, args, path)?;
                self.done(c, t, expected, path)
            }
            Expr::App(f, args) => {
                let (c, t) = self.app(f, args, path)?;
                self.done(c, t, expected, path)
            }
            Expr::Fn(params, body) => self.lambda(params, body, expected, path),
            Expr::Let(binds, body) => {
                let mark = self.locals.len();
                let r = self.let_expr(binds, body, expected, path);
                self.locals.truncate(mark);
                r
            }
            Expr::If(c, t, el) => {
                let cc = self.synth(c, Some(&Ty::bool()), &path.cond())?.0;
                let (tc, tt) = self.synth(t, expected, &path.then_branch())?;
                let ec = self.synth(el, Some(&tt), &path.else_branch())?.0;
                Ok((Core::If(Box::new(cc), Box::new(tc), Box::new(ec)), tt))
            }
            Expr::Match(s, arms) => self.match_expr(s, arms, expected, path),
            Expr::The(t, inner) => {
                let ty = self.annotation(t, &path.ann())?;
                let c = self.synth(inner, Some(&ty), &path.expr())?.0;
                self.done(c, ty, expected, path)
            }
            Expr::Quote(inner) => {
                // Against an expected `(Code T)`, check the body against `T`, so that what is
                // known about `T` (e.g. for a GADT match) reaches it.
                let body_expected = expected.and_then(|exp| match &*self.tvs.head(exp) {
                    Ty::Con(n, args) if n == "Code" && args.len() == 1 => Some(args[0].clone()),
                    _ => None,
                });
                // Building a quote runs none of its body (A7): the body's effects go to a
                // discarded row, and a splice inside switches back to this stage's row.
                let quoted = self.tvs.fresh_row(self.level);
                let outer = std::mem::replace(&mut self.eff, quoted);
                self.outer_effs.push(outer);
                // Quoted code runs where it is spliced in: it owns its groups' `div` as a body
                // does, in the discarded row or on its own spine.
                self.spine_fns
                    .extend(crate::total::spine_fns(inner, &path.quoted()));
                let owner = self.owner_eff.replace(self.eff.clone());
                self.outer_owners.push(owner);
                self.stage += 1;
                let r = self.synth(inner, body_expected.as_ref(), &path.quoted());
                self.stage -= 1;
                self.owner_eff = self.outer_owners.pop().expect("pushed above");
                self.eff = self.outer_effs.pop().expect("pushed above");
                let (c, t) = r?;
                if body_expected.is_some() {
                    return Ok((Core::Quote(Box::new(c)), Ty::app("Code", vec![t])));
                }
                self.done(
                    Core::Quote(Box::new(c)),
                    Ty::app("Code", vec![t]),
                    expected,
                    path,
                )
            }
            Expr::Handle(h) => self.handle(h, expected, path),
            Expr::LetRec(lr) => {
                let mark = self.locals_mark();
                let r = self.letrec_expr(lr, expected, path);
                self.truncate_locals(mark);
                r
            }
            Expr::Splice(inner) => {
                let t = self.tvs.fresh(self.level);
                let code = Ty::app("Code", vec![t.clone()]);
                if self.stage == 0 {
                    if !top_splice {
                        return Err(Diagnostic::new(
                            "type.splice_outside_quote",
                            "splice is only allowed inside quote, or as a definition's entire body",
                        )
                        .at_path(path)
                        .hint("wrap the surrounding code in (quote ...), or make (splice ...) the whole definition body, e.g. (def x : TYPE (splice ...))"));
                    }
                    let c = self.synth(inner, Some(&code), &path.spliced())?.0;
                    // Running the generated code can fault or diverge (A7).
                    self.add_labels(Labels::EXN.union(Labels::DIV), path)?;
                    return self.done(Core::Splice(Box::new(c)), t, expected, path);
                }
                // Equations from an arm at this stage or later hold only when the quoted code
                // runs, but the splice runs when the quote is built.
                if self.refined_stages.iter().any(|(s, _)| *s >= self.stage) {
                    return Err(Diagnostic::new(
                        "type.splice_under_refinement",
                        "this splice runs when the quote is built, but it is inside a match arm \
                         whose type refinements only hold when the quoted code runs",
                    )
                    .at_path(path)
                    .hint("move the splice outside the match, or bind its result to a variable before the quote"));
                }
                // The splice runs when the enclosing quote is built: the outer stage's effects.
                let outer = self.outer_effs.pop().expect("a quote is open at stage > 0");
                let inner_eff = std::mem::replace(&mut self.eff, outer);
                let owner = self.outer_owners.pop().expect("pushed with the row");
                let inner_owner = std::mem::replace(&mut self.owner_eff, owner);
                self.stage -= 1;
                let r = self.synth(inner, Some(&code), &path.spliced());
                self.stage += 1;
                let outer = std::mem::replace(&mut self.eff, inner_eff);
                self.outer_effs.push(outer);
                let owner = std::mem::replace(&mut self.owner_eff, inner_owner);
                self.outer_owners.push(owner);
                let c = r?.0;
                self.done(Core::Splice(Box::new(c)), t, expected, path)
            }
        }
    }

    fn done(
        &mut self,
        c: Core,
        actual: Ty,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        if let Some(exp) = expected {
            self.unify_at(exp, &actual, path)?;
        }
        Ok((c, actual))
    }

    /// Starts checking the body of definition `name` at the current level: named holes are
    /// per definition, and their shared variables live at this level (TH1).
    pub(crate) fn enter_def(&mut self, name: &str) {
        self.current_def = name.to_string();
        self.def_level = self.level;
        self.named_holes.clear();
    }

    /// A hole: a fresh type variable, shared by a definition's holes of one name, recorded with
    /// its context for the report (TH1).
    #[inline(never)]
    fn hole(&mut self, h: &alang_syntax::Hole, path: &AstPath) -> Result<(Core, Ty), Diagnostic> {
        if self.stage > 0 {
            return Err(hole_in_quote(h, path));
        }
        let ty = match &h.name {
            Some(n) => match self.named_holes.get(n) {
                Some(t) => t.clone(),
                None => {
                    // At the body's level, not this occurrence's: a `let` around the first
                    // occurrence must not generalize what the other occurrences share. But in
                    // a match arm with type equations, a variable from outside the arm may
                    // not be bound, so there it is the innermost such arm's level (no `let`
                    // inside the arm generalizes it); `arm` lowers it to the body's level when
                    // the arm ends.
                    let refined = self
                        .refined_stages
                        .iter()
                        .rev()
                        .find(|(s, _)| *s >= self.stage)
                        .map(|(_, l)| *l);
                    let level = refined.unwrap_or(self.def_level);
                    let t = self.tvs.fresh(level);
                    self.named_holes.insert(n.clone(), t.clone());
                    t
                }
            },
            None => self.tvs.fresh(self.level),
        };
        // Each local's scheme as it is here: a `letrec` member is still monomorphic in its own
        // group's bodies, though it is generalized afterwards.
        let mut seen: HashSet<&str> = HashSet::new();
        let visible: Vec<&LocalBinding> = self
            .locals
            .iter()
            .rev()
            .filter(|b| b.stage == self.stage && b.name != "_" && seen.insert(b.name.as_str()))
            .collect();
        let rec_locals = visible
            .iter()
            .filter(|b| self.letrec_open.contains(&b.id))
            .map(|b| b.name.clone())
            .collect();
        let locals = visible
            .iter()
            .map(|b| (b.name.clone(), self.local_schemes[b.id as usize].clone()))
            .collect();
        let local_ids = visible.iter().map(|b| b.id).collect();
        let def_inferred = self.batch.contains_key(&self.current_def)
            && !self.annotated.contains(&self.current_def);
        self.holes.push(crate::holes::HoleSite {
            def: self.current_def.clone(),
            def_inferred,
            rec_locals,
            local_ids,
            name: h.name.clone(),
            index: h.index,
            path: path.clone(),
            ty: ty.clone(),
            eff: self.eff.clone(),
            locals,
        });
        Ok((
            Core::Hole {
                name: h.name.clone(),
                index: h.index,
            },
            ty,
        ))
    }

    fn annotation(&mut self, t: &SType, path: &AstPath) -> Result<Ty, Diagnostic> {
        let scoped = self.scoped_tyvars.clone();
        let lookup = |n: &str, k: VarKind| {
            scoped
                .iter()
                .rev()
                .find(|(m, _, j)| m == n && *j == k)
                .map(|(_, t, _)| t.clone())
        };
        // A hole is a fresh row variable: an arrow written without `!` constrains nothing.
        let tvs = &mut self.tvs;
        let level = self.level;
        let mut hole = || tvs.fresh_row(level);
        convert_type(self.env, t, &lookup, &mut hole, path)
    }

    /// Why the claim on `name` removed nothing, when a mutable cell is the reason: its own body
    /// reads a function from one, or an input may hand it one holding a function.
    fn cell_claim_why(&self, name: &str) -> Option<String> {
        let reads = self.env.heap_readers.contains(name) || self.heap_readers.contains(name);
        let scheme = self
            .batch
            .get(name)
            .or_else(|| self.env.globals.get(name))?;
        if !spine_labels(&scheme.ty).contains(Labels::DIV) {
            return None;
        }
        if reads {
            Some(format!(
                "`{name}` is assumed total, but the claim removes nothing: its own body reads a \
                 function from a mutable cell (Ref, Array, Chan, Mutex or Task), which may call \
                 back into `{name}` through the cell; add div to the enclosing annotation's row"
            ))
        } else if cell_input(self.env, &scheme.ty) {
            Some(format!(
                "`{name}` is assumed total, but the claim removes nothing: what it is given (a \
                 parameter, a callback's argument or result, an operation's result) may hold a \
                 mutable cell (Ref, Array, Chan, Mutex or Task) that may contain a function, and \
                 a function read from it may call back into `{name}`; add div to the enclosing \
                 annotation's row"
            ))
        } else {
            None
        }
    }

    fn app(&mut self, f: &Expr, args: &[Expr], path: &AstPath) -> Result<(Core, Ty), Diagnostic> {
        let (mut core, mut fty) = self.synth(f, None, &path.head())?;
        // A `letrec` member, or a callee assumed total, at the head: a refused call to it
        // explains its `div`.
        let head_why = match (&core, f) {
            (Core::Local { id, .. }, Expr::Var(name)) if self.letrec_locals.contains(id) => {
                Some(letrec_div_why(name))
            }
            // The claim removed nothing: a cell holding a function, or a heap read of its own.
            (Core::Global { name, .. }, Expr::Var(_))
                if self.env.assumed.contains(name)
                    && !self.eval_rows.contains_key(name)
                    && let Some(why) = self.cell_claim_why(name) =>
            {
                Some(why)
            }
            // Not a member of the group being checked: the claim applies after it.
            (Core::Global { name, .. }, Expr::Var(_))
                if self.env.assumed.contains(name) && !self.eval_rows.contains_key(name) =>
            {
                // `strip_div` left `div` on the spine when it could not route an input's.
                let scheme = self.batch.get(name).or_else(|| self.env.globals.get(name));
                Some(
                    if scheme.is_some_and(|s| spine_labels(&s.ty).contains(Labels::DIV)) {
                        format!(
                            "`{name}` is assumed total, but the claim removes nothing: a parameter's \
                         row has `div` (a closed row, or one inside a type or effect \
                         argument or an operation's signature); write that row without div, \
                         as a row variable e that is also on the result's row"
                        )
                    } else {
                        format!(
                            "`{name}` is assumed total, which covers its own recursion but not the \
                         functions passed to it: an argument here may diverge, so the call has \
                         `div`; add div to the enclosing annotation's row, or pass a total \
                         function"
                        )
                    },
                )
            }
            _ => None,
        };
        let unit = [Expr::Lit(Lit::Unit)];
        let zero_args = args.is_empty();
        let args: &[Expr] = if zero_args { &unit } else { args };
        for (i, a) in args.iter().enumerate() {
            let apath = if zero_args { path.clone() } else { path.arg(i) };
            let (param, row, res) = self.split_fun(&fty, &apath)?;
            let ac = match self.synth(a, Some(&param), &apath) {
                Ok((c, _)) => c,
                Err(d) => return Err(self.explain_closed_rows(f, d)),
            };
            // The call itself: its latent effects happen here. A closed row is opened first (as
            // instantiation does, A2): a function value reached through a call or a variable
            // (`((ref-get cell) x)`) would otherwise close the whole context to its labels.
            let row = match self.tvs.row_parts(&row) {
                (labels, user, None) => {
                    Ty::open_row_with(labels, user, self.tvs.fresh_row(self.level))
                }
                _ => row,
            };
            self.unify_effect(&row, path)
                .map_err(|d| self.explain_div(head_why.clone(), &row, d))?;
            core = Core::App(Box::new(core), Box::new(ac));
            fty = res;
        }
        Ok((core, fty))
    }

    /// `d` (refusing a call's effects) with `why` the call has `div`, when `div` is among the
    /// refused labels: the generic hint's `assume-total` cannot apply to a local function, or
    /// already applies to the callee. Replaces the hint when only `div` is refused, else adds to it.
    fn explain_div(&self, why: Option<String>, row: &Ty, d: Diagnostic) -> Diagnostic {
        let Some(why) = why else { return d };
        if d.code != "type.effect_mismatch" {
            return d;
        }
        // What the call has that the context refuses, as `effect_error` computes it.
        let (l1, u1, _) = self.tvs.row_parts(row);
        let (l2, u2, _) = self.tvs.row_parts(&self.eff);
        let refused = RowLabels::new(l1, u1).minus(&RowLabels::new(l2, u2));
        if !refused.builtin.contains(Labels::DIV) {
            return d;
        }
        let only_div = refused.user.is_empty() && refused.builtin.minus(Labels::DIV).is_empty();
        let hint = match (&d.hint, only_div) {
            (Some(h), false) => format!("{h}; {why}"),
            _ => why,
        };
        d.hint(hint)
    }

    /// `d` (from an argument to `f`) with the reason a closed row there is fixed, when `f` names
    /// a non-value of the batch whose rows were closed to `[]` (A9). Its type shows no row, so
    /// without this the `[]` is a mystery.
    fn explain_closed_rows(&self, f: &Expr, d: Diagnostic) -> Diagnostic {
        let Expr::Var(name) = f else { return d };
        if d.code != "type.effect_mismatch" || !self.closed_rows.contains(name) {
            return d;
        }
        d.hint(format!(
            "`{name}` is not a syntactic value, so the effects of the functions in its type were \
             fixed to [] when it was defined; make it a function, e.g. (def {name} (fn (…) …)), \
             or annotate it with the row it needs, e.g. (! [io] T)"
        ))
    }

    /// `t` as a function type (parameter, row, result), turning an unbound variable into one if
    /// needed.
    fn split_fun(&mut self, t: &Ty, path: &AstPath) -> Result<(Ty, Ty, Ty), Diagnostic> {
        match self.tvs.resolve(t) {
            Ty::Fun(a, e, r) => Ok((*a, *e, *r)),
            Ty::Var(_) => {
                let a = self.tvs.fresh(self.level);
                let e = self.tvs.fresh_row(self.level);
                let r = self.tvs.fresh(self.level);
                self.unify_at(&Ty::arrow(a.clone(), e.clone(), r.clone()), t, path)?;
                Ok((a, e, r))
            }
            other => {
                let ts = type_text(&self.tvs.to_surface(&other, &mut Namer::new()));
                Err(Diagnostic::new(
                    "type.not_a_function",
                    format!("this has type {ts}, which is not a function, so it cannot be applied to an argument"),
                )
                .at_path(path)
                .actual(ts))
            }
        }
    }

    /// At the watched lambda: assumes each of the enclosing definition's type variables that
    /// the paused frame's locals (`Watch::held`) agree on, as a local equation, and records
    /// them (D1.5). A variable no value shows, or two values disagree on, stays rigid. The
    /// mark to restore once the body is checked, when anything was assumed (None otherwise).
    fn assume_instance(&mut self) -> Option<LocalMark> {
        let held = self
            .watch
            .as_mut()
            .map(|w| std::mem::take(&mut w.held))
            .unwrap_or_default();
        let r = self.assume_held(&held);
        if let Some(w) = &mut self.watch {
            w.held = held;
        }
        r
    }

    /// `assume_instance`, with the watch's `held` taken out of it.
    fn assume_held(&mut self, held: &[(String, Shape<String>)]) -> Option<LocalMark> {
        // Only the definition's own type variables (rigid skolems) are assumed; row variables
        // and every other type are left as they are.
        let vars: Vec<(String, u32)> = self
            .scoped_tyvars
            .iter()
            .filter_map(|(n, t, k)| match (k, t) {
                (VarKind::Type, Ty::Skolem(id, _)) => Some((n.clone(), *id)),
                _ => None,
            })
            .collect();
        if held.is_empty() || vars.is_empty() {
            return None;
        }
        // The innermost local of each name is the frame's visible binder of it (N2); a local
        // with a polymorphic scheme is skipped.
        let locals: Vec<(Ty, &Shape<String>)> = held
            .iter()
            .filter_map(|(name, shape)| {
                let l = self.locals.iter().rev().find(|l| &l.name == name)?;
                let s = &self.local_schemes[l.id as usize];
                s.vars.is_empty().then(|| (self.tvs.zonk(&s.ty), shape))
            })
            .collect();
        let var = |t: &Ty| match t {
            Ty::Skolem(id, _) => vars.iter().position(|(_, v)| v == id),
            _ => None,
        };
        let solved = crate::instance::solve(self.env, &locals, vars.len(), &var);
        let mark = self.tvs.local_mark();
        let (mut instance, mut assumed, mut clashes) = (Vec::new(), Vec::new(), Vec::new());
        for (i, (name, id)) in vars.iter().enumerate() {
            if solved.clashed[i] {
                clashes.push(name.clone());
                continue;
            }
            let Some(t) = solved.reads[i].ground() else {
                continue;
            };
            // A refused equation (a sendable or first-order skolem the type can't be) binds
            // nothing: the variable stays rigid.
            if self.tvs.assume(self.env, *id, &t).is_ok() {
                let text = type_text(&self.tvs.to_surface(&t, &mut Namer::new()));
                instance.push((name.clone(), text));
                assumed.push((*id, t));
            }
        }
        let any = !instance.is_empty();
        if let Some(w) = &mut self.watch {
            w.instance = instance;
            w.assumed = assumed;
            w.clashes = clashes;
        }
        any.then_some(mark)
    }

    fn lambda(
        &mut self,
        params: &[String],
        body: &Expr,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let unit_param = ["_".to_string()];
        let zero_args = params.is_empty();
        let params: &[String] = if zero_args { &unit_param } else { params };
        for (i, p) in params.iter().enumerate() {
            if p != "_" && params[..i].contains(p) {
                return Err(duplicate_binding(p, &path.param(i)));
            }
        }
        let param_tys: Vec<Ty> = params
            .iter()
            .map(|_| {
                if zero_args {
                    Ty::unit()
                } else {
                    self.tvs.fresh(self.level)
                }
            })
            .collect();
        let ret = self.tvs.fresh(self.level);
        // Each arrow gets its own row.
        let rows: Vec<Ty> = params
            .iter()
            .map(|_| self.tvs.fresh_row(self.level))
            .collect();
        let fty = param_tys
            .iter()
            .zip(&rows)
            .rev()
            .fold(ret.clone(), |acc, (p, e)| {
                Ty::arrow(p.clone(), e.clone(), acc)
            });
        if let Some(exp) = expected {
            self.unify_at(exp, &fty, path)?;
        }
        let mark = self.locals.len();
        let ids: Vec<LocalId> = params
            .iter()
            .zip(&param_tys)
            .map(|(p, t)| self.new_local(p, Scheme::mono(t.clone())))
            .collect();
        // The body runs when the innermost arrow is applied: its effects are that arrow's row.
        let body_eff = rows.last().expect("one row per param").clone();
        let watched = self.watch.as_ref().is_some_and(|w| &w.at == path);
        if let Some(w) = &mut self.watch
            && watched
        {
            w.found = Some((self.current_def.clone(), fty.clone(), body_eff.clone()));
        }
        // The paused instance holds while the watched body is checked, as an arm's equations
        // hold in its arm (D1.5, N1).
        let stages = self.refined_stages.len();
        let assumed = if watched {
            self.assume_instance()
        } else {
            None
        };
        if assumed.is_some() {
            self.refined_stages.push((self.stage, self.level));
        }
        // A lambda on the definition's result spine owns the `div` of the groups used inside it.
        let owner = if self.spine_fns.contains(&path.to_string()) {
            Some(self.owner_eff.replace(body_eff.clone()))
        } else {
            None
        };
        let saved = std::mem::replace(&mut self.eff, body_eff);
        let r = self.synth(body, Some(&ret), &path.fn_body());
        self.eff = saved;
        if let Some(o) = owner {
            self.owner_eff = o;
        }
        if let Some(m) = assumed {
            self.tvs.restore_local(m);
            self.refined_stages.truncate(stages);
            self.lower_named_holes();
        }
        self.locals.truncate(mark);
        let body_core = r?.0;
        let core = ids
            .iter()
            .zip(&param_tys)
            .rev()
            .fold(body_core, |acc, (id, t)| Core::Lam {
                param: *id,
                param_ty: t.clone(),
                body: Box::new(acc),
            });
        Ok((core, fty))
    }

    /// The caller truncates `locals` afterwards.
    fn let_expr(
        &mut self,
        binds: &[(String, Expr)],
        body: &Expr,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let mut bound = Vec::new();
        for (i, (name, value)) in binds.iter().enumerate() {
            let (vc, scheme, tparams, rows) = self
                .binding(value, &path.bind(i))
                .map_err(|d| let_names_itself(d, name, value))?;
            let id = self.new_local(name, scheme);
            self.record_owners(Owner::Local(id), &tparams);
            self.record_row_owners(Owner::Local(id), &rows);
            bound.push((id, tparams, vc));
        }
        let (bc, bt) = self.synth(body, expected, &path.let_body())?;
        let core = bound
            .into_iter()
            .rev()
            .fold(bc, |acc, (id, tparams, vc)| Core::Let {
                id,
                tparams,
                value: Box::new(vc),
                body: Box::new(acc),
            });
        Ok((core, bt))
    }

    /// Infers a `let`-bound value one level deeper, and generalizes it if it is a syntactic value.
    /// Returns its Core, its scheme, its type parameters and its quantified rows (as `Ty::Var`s).
    fn binding(
        &mut self,
        value: &Expr,
        path: &AstPath,
    ) -> Result<(Core, Scheme, Vec<Ty>, Vec<Ty>), Diagnostic> {
        let handles = self.handle_rows.len();
        self.level += 1;
        let r = self.synth(value, None, path);
        self.level -= 1;
        let (vc, vt) = r?;
        // A handle's own conflict first: it is the more precise location.
        // The handles inside the value: only their rows can be generalized here.
        if let Some((_, d)) = self.check_handle_rows(handles, false).into_iter().next() {
            return Err(d);
        }
        let env = self.env;
        self.tvs
            .merge_nested(env, &vt)
            .map_err(|e| duplicate_labels(&self.tvs, &vt, e, path))?;
        if !is_value(value) {
            let level = self.level;
            self.tvs.lower_levels(&vt, level);
            return Ok((vc, Scheme::mono(vt), vec![], vec![]));
        }
        if let Some(d) = self.decide_heap_reads(Some(self.level)).into_iter().next() {
            return Err(d);
        }
        self.tvs
            .collapse_links(env, self.level, std::slice::from_ref(&vt))
            .map_err(|(e, task, call, at)| unify_error(&self.tvs, &task, &call, e, &at))?;
        let q = self.tvs.quantifiable(&vt, self.level);
        let qr = self.tvs.quantifiable_rows(&vt, self.level);
        let scheme = self.tvs.close_over(&vt, &q, &qr);
        // Its unquantified pinned rows live on in the environment, at this level (H37).
        self.tvs.lower_pinned(&vt, self.level);
        Ok((
            vc,
            scheme,
            q.into_iter().map(Ty::Var).collect(),
            qr.into_iter().map(Ty::Var).collect(),
        ))
    }

    /// `(letrec …)` (LR1), like a top-level group: the members are monomorphic while their
    /// values are checked one level deeper, then each is generalized (they are all lambdas) for
    /// the body. The steps follow `binding`'s. The caller truncates `locals` afterwards.
    fn letrec_expr(
        &mut self,
        lr: &LetRec,
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        // The group's own totality (as a top-level group's): its non-structural references.
        let sites = crate::total::letrec_div_sites(lr, path);
        let diverges = !sites.is_empty();
        self.div_sites.extend(sites);
        let handles = self.handle_rows.len();
        self.level += 1;
        let r = self.letrec_values(lr, diverges, path);
        self.level -= 1;
        let (ids, tys, values) = r?;
        if let Some((_, d)) = self.check_handle_rows(handles, false).into_iter().next() {
            return Err(d);
        }
        let env = self.env;
        for (i, t) in tys.iter().enumerate() {
            self.tvs
                .merge_nested(env, t)
                .map_err(|e| duplicate_labels(&self.tvs, t, e, &path.bind(i)))?;
        }
        if let Some(d) = self.decide_heap_reads(Some(self.level)).into_iter().next() {
            return Err(d);
        }
        self.tvs
            .collapse_links(env, self.level, &tys)
            .map_err(|(e, task, call, at)| unify_error(&self.tvs, &task, &call, e, &at))?;
        // Every member's quantifiable set is taken before any pinned row is lowered, mirroring
        // `binding`'s order (pinned rows are never quantified, so this is an ordering choice).
        let quantified: Vec<_> = tys
            .iter()
            .map(|t| {
                let q = self.tvs.quantifiable(t, self.level);
                let qr = self.tvs.quantifiable_rows(t, self.level);
                (self.tvs.close_over(t, &q, &qr), q, qr)
            })
            .collect();
        // As `binding`: unquantified pinned rows live on at this level (H37).
        for t in &tys {
            self.tvs.lower_pinned(t, self.level);
        }
        let mut binds = Vec::with_capacity(ids.len());
        for (((id, ty), value), (scheme, q, qr)) in
            ids.into_iter().zip(tys).zip(values).zip(quantified)
        {
            self.local_schemes[id as usize] = scheme;
            let tparams: Vec<Ty> = q.into_iter().map(Ty::Var).collect();
            let rows: Vec<Ty> = qr.into_iter().map(Ty::Var).collect();
            self.record_owners(Owner::Local(id), &tparams);
            self.record_row_owners(Owner::Local(id), &rows);
            binds.push(RecBinding {
                id,
                tparams,
                ty,
                value,
            });
        }
        let (bc, bt) = self.synth(&lr.body, expected, &path.let_body())?;
        Ok((
            Core::LetRec {
                binds,
                body: Box::new(bc),
            },
            bt,
        ))
    }

    /// `letrec_expr`'s members, one level deeper: each bound monomorphically (to its annotation,
    /// converted like `(the T e)`, or a fresh variable), then every value checked against it.
    #[allow(clippy::type_complexity)]
    fn letrec_values(
        &mut self,
        lr: &LetRec,
        diverges: bool,
        path: &AstPath,
    ) -> Result<(Vec<LocalId>, Vec<Ty>, Vec<Core>), Diagnostic> {
        let mut ids = Vec::with_capacity(lr.binds.len());
        let mut tys = Vec::with_capacity(lr.binds.len());
        for (i, b) in lr.binds.iter().enumerate() {
            let t = match &b.ann {
                Some(a) => self.annotation(a, &path.bind(i).ty())?,
                None => self.tvs.fresh(self.level),
            };
            let id = self.new_local(&b.name, Scheme::mono(t.clone()));
            self.letrec_open.insert(id);
            if diverges {
                self.letrec_locals.insert(id);
            }
            ids.push(id);
            tys.push(t);
        }
        let mut values = Vec::with_capacity(lr.binds.len());
        self.in_group.extend(ids.iter().copied());
        let r = lr
            .binds
            .iter()
            .zip(&tys)
            .enumerate()
            .try_for_each(|(i, (b, t))| {
                values.push(self.synth(&b.value, Some(t), &path.bind(i))?.0);
                Ok(())
            });
        for id in &ids {
            self.in_group.remove(id);
        }
        // In the body, a call is no longer recursion.
        for id in &ids {
            self.letrec_open.remove(id);
        }
        r?;
        Ok((ids, tys, values))
    }

    fn ctor_app(
        &mut self,
        name: &str,
        args: &[Expr],
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let env = self.env;
        let Some(info) = env.ctor(name) else {
            return Err(unknown_name(
                "resolve.unknown_ctor",
                "constructor",
                name,
                env.ctors.keys().map(String::as_str),
                path,
            ));
        };
        if info.fields.len() != args.len() {
            return Err(ctor_arity(name, info.fields.len(), args.len(), path));
        }
        // Row parameters (H10) get fresh row variables too; Core records type arguments only.
        let (inst, rows) = self.tvs.instantiate_vars(&info.scheme, self.level, "");
        let mut cargs = Vec::new();
        for (i, (a, f)) in args.iter().zip(&info.fields).enumerate() {
            let field = subst_scheme(f, &inst, &rows);
            cargs.push(self.synth(a, Some(&field), &path.arg(i))?.0);
        }
        let ty = Ty::Con(
            info.type_name.clone(),
            info.result
                .iter()
                .map(|r| subst_scheme(r, &inst, &rows))
                .collect(),
        );
        let core = Core::Ctor {
            name: name.to_string(),
            type_name: info.type_name.clone(),
            index: info.index,
            inst,
            args: cargs,
        };
        Ok((core, ty))
    }

    fn match_expr(
        &mut self,
        scrut: &Expr,
        arms: &[Arm],
        expected: Option<&Ty>,
        path: &AstPath,
    ) -> Result<(Core, Ty), Diagnostic> {
        let (sc, st) = self.synth(scrut, None, &path.scrutinee())?;
        let result = match expected {
            Some(t) => t.clone(),
            None => self.tvs.fresh(self.level),
        };
        let mut out = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let mark = self.locals.len();
            let r = self.arm(arm, &st, &result, &path.arm(i));
            self.locals.truncate(mark);
            out.push(r?);
        }
        let pats: Vec<CPat> = out.iter().map(|a| a.pat.clone()).collect();
        let zonked = self.tvs.zonk(&st);
        crate::exhaust::check_match(self.env, &zonked, &pats, path)?;
        Ok((
            Core::Match {
                scrut: Box::new(sc),
                scrut_ty: st,
                arms: out,
            },
            result,
        ))
    }

    fn arm(
        &mut self,
        arm: &Arm,
        scrut_ty: &Ty,
        result: &Ty,
        path: &AstPath,
    ) -> Result<CoreArm, Diagnostic> {
        let mark = self.tvs.local_mark();
        let stages = self.refined_stages.len();
        self.level += 1;
        let r = self.arm_inner(arm, scrut_ty, result, path);
        self.level -= 1;
        self.refined_stages.truncate(stages);
        self.tvs.restore_local(mark);
        self.lower_named_holes();
        r
    }

    /// Named holes first met in a refining arm live at its level (`hole`); once its
    /// equations are gone, they move to the enclosing refining arm's level, or the body's, so
    /// that no enclosing `let` generalizes what other occurrences share.
    fn lower_named_holes(&mut self) {
        let level = self
            .refined_stages
            .last()
            .map_or(self.def_level, |(_, l)| *l);
        let holes: Vec<Ty> = self.named_holes.values().cloned().collect();
        for t in holes {
            self.tvs.lower_levels(&t, level);
        }
    }

    fn arm_inner(
        &mut self,
        arm: &Arm,
        scrut_ty: &Ty,
        result: &Ty,
        path: &AstPath,
    ) -> Result<CoreArm, Diagnostic> {
        let mut bound = Vec::new();
        let equations = self.tvs.eq_log.len();
        let pat = self.pattern(&arm.pat, scrut_ty, &path.pat(), &mut bound)?;
        if self.tvs.eq_log.len() > equations {
            self.refined_stages.push((self.stage, self.level));
        }
        let body = self.synth(&arm.rhs, Some(result), &path.rhs())?.0;
        Ok(CoreArm { pat, body })
    }

    /// Checks `p` against `expected`, binding its variables (monomorphically) as locals.
    fn pattern(
        &mut self,
        p: &Pattern,
        expected: &Ty,
        path: &AstPath,
        bound: &mut Vec<String>,
    ) -> Result<CPat, Diagnostic> {
        match p {
            Pattern::Wild => Ok(CPat::Wild),
            Pattern::Var(n) => {
                if bound.contains(n) {
                    return Err(duplicate_binding(n, path));
                }
                bound.push(n.clone());
                Ok(CPat::Bind(
                    self.new_local(n, Scheme::mono(expected.clone())),
                ))
            }
            Pattern::Lit(l) => {
                self.unify_at(expected, &lit_ty(l), path)?;
                Ok(CPat::Lit(l.clone()))
            }
            Pattern::Ctor(name, fields) => {
                let env = self.env;
                let Some(info) = env.ctor(name) else {
                    return Err(unknown_name(
                        "resolve.unknown_ctor",
                        "constructor",
                        name,
                        env.ctors.keys().map(String::as_str),
                        path,
                    ));
                };
                if info.fields.len() != fields.len() {
                    return Err(ctor_arity(name, info.fields.len(), fields.len(), path));
                }
                // A negative data type can hold a function taking the type itself, so matching
                // it can tie a recursive knot (`(R g)` then `(g r)`): `div`.
                if env.data(&info.type_name).is_some_and(|d| d.negative) {
                    self.add_labels(Labels::DIV, path).map_err(|d| {
                        d.hint(format!(
                            "`{}` is a negative data type (a constructor field takes the type itself as a function argument), so matching it may recurse forever and has `div`; add div to the row, or add (assume-total NAME)",
                            info.type_name
                        ))
                    })?;
                }
                let level = self.level;
                // A refining constructor binds all its variables rigidly: under an equation such
                // as `t := List a`, the arm must not be able to choose `a`. Unifying with a
                // concrete scrutinee binds these skolems as local equations instead.
                let refines = info.refines();
                let existential = info.existentials();
                let inst: Vec<Ty> = info
                    .scheme
                    .vars
                    .iter()
                    .zip(&existential)
                    .map(|(v, ex)| {
                        if refines || *ex {
                            self.tvs.fresh_skolem_at(&v.name, level)
                        } else {
                            self.tvs.fresh_with(level, v.first_order)
                        }
                    })
                    .collect();
                // Row parameters never refine and are never existential (H10).
                let rows: Vec<Ty> = (0..info.scheme.rows)
                    .map(|_| self.tvs.fresh_row(level))
                    .collect();
                let result_ty = Ty::Con(
                    info.type_name.clone(),
                    info.result
                        .iter()
                        .map(|r| subst_scheme(r, &inst, &rows))
                        .collect(),
                );
                if refines {
                    // Refinement happens only through the constructor's own type arguments. A
                    // refining pattern on a value of unknown (skolem) type, or of another type,
                    // would be a type-case, so it is an ordinary mismatch. An unbound variable is
                    // refined as a whole, which hits the floor (`gadt_needs_annotation`).
                    let r = match &*self.tvs.head(expected) {
                        Ty::Con(n, _) if *n == info.type_name => {
                            // Same head: unification proceeds pairwise over the arguments.
                            self.tvs
                                .unify_refining(self.env, expected, &result_ty, level)
                        }
                        Ty::Var(_) => self
                            .tvs
                            .unify_refining(self.env, expected, &result_ty, level),
                        other => Err(UnifyError::Mismatch(
                            self.tvs.zonk(other),
                            self.tvs.zonk(&result_ty),
                        )),
                    };
                    r.map_err(|e| unify_error(&self.tvs, expected, &result_ty, e, path))?;
                } else {
                    self.unify_at(expected, &result_ty, path)?;
                }
                let mut out = Vec::new();
                for (i, (fp, ft)) in fields.iter().zip(&info.fields).enumerate() {
                    let field = subst_scheme(ft, &inst, &rows);
                    out.push(self.pattern(fp, &field, &path.field(i), bound)?);
                }
                Ok(CPat::Ctor {
                    name: name.clone(),
                    type_name: info.type_name.clone(),
                    index: info.index,
                    fields: out,
                })
            }
        }
    }
}

/// Why a call to the `letrec` member `name` has `div` (`explain_div`).
fn letrec_div_why(name: &str) -> String {
    format!(
        "`{name}` is a letrec function that may recurse forever, so calling it has `div`; \
         recurse structurally on a parameter, add div to the enclosing annotation's row, or \
         move `{name}` to a top-level definition and claim (assume-total {name})"
    )
}
