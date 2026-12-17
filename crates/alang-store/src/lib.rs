#![allow(clippy::result_large_err)]
//! The alang codebase store: content-addressed definitions (spec §4).

mod assume;
mod batch;
mod breakat;
mod codebase;
mod context;
mod convert;
mod db;
mod decode;
mod effect;
mod encode;
mod fix;
mod group;
mod hash;
mod hir;
mod holes;
mod keywords;
mod laws;
mod libs;
mod locks;
mod modular;
mod name_context;
mod notes;
mod patch;
mod preconds;
mod prelude;
mod probe;
mod proofs;
mod props;
mod redefine;
mod refs;
mod rename;
mod requires;
mod resolve;
mod rows;
mod scratch;
mod srcmap;
mod via;
mod view;
mod walk;

pub use alang_types::ViaRole;
pub use assume::Assumption;
pub use batch::{HashError, HashedBatch, NoExternal, Resolve, hash_batch};
pub use breakat::{BreakAt, BreakTarget, debug_break_in};
pub use codebase::{
    BareFind, Builtin, Codebase, Defined, Item, Moved, Refinement, Source, Stale, TodoItem,
    Updated, Viewed,
};
pub use context::{EvalContext, edge_wrap};
pub use db::{
    CheckRecord, HOLES_SINCE, IMAGE_VERSION, KEYWORDS_SINCE, Kind, LETREC_SINCE, LogEntry,
    MemberRef, OLDER_ALANG_HINT, REWRITE_HINT, UNPRINTABLE_HINT, UNPRINTABLE_MIGRATE_HINT,
    spec_key,
};
pub use decode::{DecodeError, decode_data_group, decode_effect, decode_term_group};
pub use effect::hash_effect;
pub use encode::{
    EFFECT_DOMAIN, encode_data_group, encode_data_shape, encode_effect, encode_term_group,
    encode_term_shape,
};
pub use group::{HashedGroup, hash_data_group, hash_term_group};
pub use hash::Hash;
pub use hir::*;
pub use holes::{HoleInfo, Span};
pub use libs::{Bundle, Changed, DepEntry, Installed, Lib, Listing, Manifest, Removed, Upgrade};
pub use locks::{Lock, LockState, LockView};
pub use modular::ModularRecord;
pub use name_context::{Dependent, NameContext};
pub use notes::{MAX_NOTE, Note, NoteSet, NoteSummary};
pub use preconds::PreconditionRecord;
pub use prelude::{net_prelude_hash, prelude_hash, tls_prelude_hash};
pub use probe::{Held, Polymorphic, Probe, ProbeAt};
pub use proofs::ProofRecord;
pub use props::{Implementation, PropInfo};
pub use redefine::Redefinition;
pub use requires::{calls_subject_on_inputs, is_guard_condition};
pub use rows::{AdequacyRow, CacheDelta, CacheRows, UnnamedLaw, Written};
pub use srcmap::{EffectOps, SourceMap, abbreviate};
pub use via::RoundTrip;
pub use view::ctor_namer;

/// A "did you mean" hint for `name`: the current names ending in `.name` (a short name written
/// where a full one is needed), or else the closest current name.
pub(crate) fn suggest_name(conn: &rusqlite::Connection, name: &str) -> Option<String> {
    let mut all: Vec<String> = Vec::new();
    for kind in [db::Kind::Data, db::Kind::Effect, db::Kind::Term] {
        all.extend(db::names(conn, kind).ok()?.into_iter().map(|(n, _)| n));
    }
    all.sort();
    all.dedup();
    let suffix = format!(".{name}");
    let full: Vec<String> = all
        .iter()
        .filter(|n| n.ends_with(&suffix))
        .map(|n| format!("`{n}`"))
        .collect();
    if !full.is_empty() {
        return Some(format!("did you mean {}?", full.join(", ")));
    }
    alang_types::suggest(name, all.iter().map(String::as_str))
        .map(|s| format!("did you mean `{s}`?"))
}
