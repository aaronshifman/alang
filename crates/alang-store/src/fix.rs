//! W1b §3: turning the checker's `Repair`s into `Fix` data.

use alang_syntax::{Diagnostic, EditFix, Fix, Located, Repair};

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
