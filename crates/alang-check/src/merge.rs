//! Merging what a check wrote on a snapshot back into the image (C5b): of two rows for the same
//! property and implementation, the stronger evidence wins.

use alang_store::{CacheDelta, CheckRecord, Codebase};
use alang_syntax::Diagnostic;

use crate::evidence::Evidence;

fn rank(r: &CheckRecord) -> ((u8, u32), u32) {
    (
        Evidence::from_parts(&r.evidence, r.bound, r.complete).strength(),
        r.trials,
    )
}

/// Whether `incoming` replaces `current`, a row for the same key that another check wrote
/// meanwhile. Of two passes, the stronger evidence (then more trials) wins: proved, then
/// exhaustive (complete, then the larger bound), sampled, example. A tie, or any pair with a
/// non-pass, goes to the newer row, `incoming`.
pub fn prefer_incoming(current: &CheckRecord, incoming: &CheckRecord) -> bool {
    if current.status == "passed" && incoming.status == "passed" {
        return rank(incoming) >= rank(current);
    }
    true
}

/// Merges `delta`, what a check wrote on a snapshot of `cb`, into `cb` in one savepoint (see
/// [`Codebase::merge_cache`] and [`prefer_incoming`]). Returns an `internal` note for each key
/// where a pass and a non-pass met: deterministic checks never disagree, so it is worth a look
/// (unless a seed was given). The newer verdict is kept.
pub fn absorb(cb: &mut Codebase, delta: &CacheDelta) -> Result<Vec<Diagnostic>, Diagnostic> {
    let mut notes = Vec::new();
    cb.merge_cache(delta, |current, incoming| {
        if (current.status == "passed") != (incoming.status == "passed") {
            notes.push(Diagnostic::new(
                "internal",
                format!(
                    "two checks of property {} disagree ({} meanwhile, {} here); the newer result is kept",
                    current.prop.hash.short(),
                    current.status,
                    incoming.status
                ),
            ));
        }
        prefer_incoming(current, incoming)
    })?;
    Ok(notes)
}
