//! W1b §3: turning the checker's `Repair`s into `Fix` data.

use alang_syntax::{
    Diagnostic, EditFix, Expr, Fix, Form, Located, PatchFix, Repair, Sexpr, TopLevel,
};

use crate::EvalContext;
use crate::codebase::{Codebase, TodoItem, stored_form};
use crate::db::{Kind, internal};
use crate::resolve::{Scope, display_form_in};

/// Todo reason codes whose re-check may carry a repair.
const FIXABLE: [&str; 5] = [
    "resolve.unknown_var",
    "resolve.unknown_ctor",
    "resolve.unknown_type",
    "type.unknown_effect",
    "type.non_exhaustive",
];

impl Codebase {
    /// Sets `fix` on each term entry whose reason may have one: the stored source re-checked
    /// as `update` would (`debug_redefinition`), its first repair as `patch` arguments. Runs
    /// after any mutation committed and never fails: an entry it can't fix keeps `None`.
    pub(crate) fn attach_fixes(&self, todo: &mut [TodoItem]) {
        let code = |t: &TodoItem| -> Option<&'static str> {
            let c = t.reason.split_once(':')?.0;
            let c = FIXABLE.iter().find(|f| **f == c)?;
            (t.kind == Kind::Term).then_some(*c)
        };
        if !todo.iter().any(|t| code(t).is_some()) {
            return;
        }
        let Ok(cx) = self.eval_context() else {
            return;
        };
        let scope = Scope::from_env(cx.env());
        for t in todo.iter_mut() {
            if let Some(c) = code(t) {
                t.fix = self.patch_fix(&cx, &scope, &t.name, c).ok().flatten();
            }
        }
    }

    /// `patch` arguments repairing the current term `name`, when re-checking its stored source
    /// gives a diagnostic with a repair that applies unambiguously to the code `view` shows.
    /// The diagnostic with the entry's reason `code` is preferred, then the first with a repair.
    fn patch_fix(
        &self,
        cx: &EvalContext,
        scope: &Scope,
        name: &str,
        code: &str,
    ) -> Result<Option<PatchFix>, Diagnostic> {
        let Some(src) = self.stored_source(Kind::Term, name)? else {
            return Ok(None);
        };
        let Err(ds) = self.debug_redefinition(cx, name, &src) else {
            return Ok(None);
        };
        let fixable = |d: &&Diagnostic| d.repair.is_some() && d.path.is_some();
        let Some(d) = ds
            .iter()
            .filter(fixable)
            .find(|d| d.code == code)
            .or_else(|| ds.iter().find(fixable))
        else {
            return Ok(None);
        };
        let (Some(path), Some(repair)) = (d.path.as_deref(), d.repair.as_deref()) else {
            return Ok(None);
        };
        let m = self
            .current_member(Kind::Term, name)?
            .ok_or_else(|| internal(format!("`{name}` has no current member")))?;
        let steps = crate::patch::path_steps(name, path)?;
        if steps.first() != Some(&"body") {
            return Ok(None);
        }
        // The repair is made in the stored form (full names, as the checker wrote it), and
        // the result printed as `view` would print it. `patch` splices into the current form
        // as `view` shows it, so both must be written in the same namespace.
        let TopLevel::Def(mut def) = stored_form(&self.conn, Kind::Term, name)? else {
            return Ok(None);
        };
        let (_, ns) = display_form_in(scope, name, &Form::Top(TopLevel::Def(def.clone())));
        // The deepest expression at or above the error's path.
        let mut k = steps.len() - 1;
        while alang_syntax::expr_at_path(&def.body, &steps[1..1 + k]).is_err() {
            if k == 0 {
                return Ok(None);
            }
            k -= 1;
        }
        let at_node = &steps[1..1 + k];
        let node = alang_syntax::expr_at_path_mut(&mut def.body, at_node)
            .map_err(|_| internal("a found path no longer resolves"))?;
        let Some(new) = repaired(node, repair) else {
            return Ok(None);
        };
        let Ok(new) = alang_syntax::parse_expr(&new) else {
            return Ok(None);
        };
        *node = new;
        // `display_form_in` only rewrites names (shortening references), never the tree's
        // shape, so `at_node` addresses the same node in the form it prints.
        let (shown, shown_ns) = display_form_in(scope, name, &Form::Top(TopLevel::Def(def)));
        if shown_ns != ns {
            return Ok(None);
        }
        let Form::Top(TopLevel::Def(def)) = shown else {
            return Ok(None);
        };
        let Ok(node) = alang_syntax::expr_at_path(&def.body, at_node) else {
            return Ok(None);
        };
        let source = node.to_sexpr().to_string();
        let path = std::iter::once(name)
            .chain(steps[..1 + k].iter().copied())
            .collect::<Vec<_>>()
            .join("/");
        let at = if m.idx == 0 {
            m.hash.to_string()
        } else {
            format!("{}:{}", m.hash, m.idx)
        };
        Ok(Some(PatchFix {
            name: name.to_string(),
            path,
            source,
            at,
        }))
    }
}

/// `node`'s source with `r` applied: the one occurrence of a renamed symbol, or the match's
/// added hole arms. `None` when it doesn't apply unambiguously.
fn repaired(node: &Expr, r: &Repair) -> Option<String> {
    match r {
        Repair::Rename { from, to } => {
            let mut s = node.to_sexpr();
            (rename_all(&mut s, from, to) == 1).then(|| s.to_string())
        }
        Repair::AddArms(pats) => {
            let Expr::Match(_, _) = node else {
                return None;
            };
            let mut s = node.to_sexpr();
            let Sexpr::List(items) = &mut s else {
                return None;
            };
            for p in pats {
                let pat = alang_syntax::read_all(p).ok()?.into_iter().next()?;
                items.push(Sexpr::List(vec![pat, Sexpr::sym("?")]));
            }
            Some(s.to_string())
        }
    }
}

/// Replaces every `Symbol(from)` in `s` with `to`; returns how many there were.
fn rename_all(s: &mut Sexpr, from: &str, to: &str) -> usize {
    match s {
        Sexpr::Symbol(t) if t == from => {
            *t = to.to_string();
            1
        }
        Sexpr::List(xs) | Sexpr::Bracket(xs) => {
            xs.iter_mut().map(|x| rename_all(x, from, to)).sum()
        }
        _ => 0,
    }
}

/// Each diagnostic's repair as an edit into `source`, the batch the call was given; every
/// repair is cleared.
pub(crate) fn with_edit_fixes(source: &str, ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    edits(ds, |paths| alang_syntax::locate_paths(source, paths))
}

/// `with_edit_fixes` for an `update` of `name`, whose source may name it relative to its
/// namespace.
pub(crate) fn with_update_edit_fixes(
    name: &str,
    source: &str,
    ds: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    edits(ds, |paths| {
        alang_syntax::locate_update_paths(source, name, paths)
    })
}

/// `with_edit_fixes` for a `patch`'s `source`, one expression placed at `root`.
pub(crate) fn with_patch_edit_fixes(
    root: &str,
    source: &str,
    ds: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    edits(ds, |paths| {
        alang_syntax::locate_paths_in_expr(source, root, paths)
    })
}

/// `ds` with every repair cleared and no fix: for calls whose source the agent did not write
/// as such (`fill`).
pub(crate) fn without_repairs(mut ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    for d in &mut ds {
        d.repair = None;
    }
    ds
}

fn edits(
    mut ds: Vec<Diagnostic>,
    locate: impl FnOnce(&[&str]) -> Vec<Option<Located>>,
) -> Vec<Diagnostic> {
    let wanted: Vec<usize> = (0..ds.len())
        .filter(|&i| ds[i].repair.is_some() && ds[i].path.is_some())
        .collect();
    if !wanted.is_empty() {
        let paths: Vec<&str> = wanted
            .iter()
            .filter_map(|&i| ds[i].path.as_deref())
            .collect();
        let found = locate(&paths);
        let fixes: Vec<Option<Fix>> = wanted
            .iter()
            .zip(found)
            .map(|(&i, l)| {
                let r = ds[i].repair.as_deref()?;
                edit_for(r, &l?)
            })
            .collect();
        for (&i, f) in wanted.iter().zip(fixes) {
            ds[i].fix = f.map(Box::new);
        }
    }
    without_repairs(ds)
}

/// The edit `r` makes to the node at `l`; none when the rename's symbol is not there exactly
/// once.
fn edit_for(r: &Repair, l: &Located) -> Option<Fix> {
    match r {
        Repair::Rename { from, to } => {
            let mut hits = l.symbols.iter().filter(|(s, _, _)| s == from);
            let (_, a, b) = hits.next()?;
            if hits.next().is_some() {
                return None;
            }
            Some(Fix::Edit(EditFix {
                offset: *a,
                length: b - a,
                replace_with: to.clone(),
            }))
        }
        // T7: the arms go just before the `match`'s closing paren.
        Repair::AddArms(pats) => Some(Fix::Edit(EditFix {
            offset: l.end.checked_sub(1)?,
            length: 0,
            replace_with: pats.iter().map(|p| format!(" ({p} ?)")).collect(),
        })),
    }
}
