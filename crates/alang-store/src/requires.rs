//! `requires` rows (V6): spec rows with their own tag, the calling convention that decides
//! which properties they filter, and the guard those properties are hashed with (A1, A3, A4).
//!
//! A requires row `target/RNAME` is a `Kind::Spec` row like a property, but its group bytes
//! start with [`REQUIRES_TAG`] and it takes no implementation parameter: its `(fn (x…) COND)` is
//! checked as a definition annotated `ANN`, the spec's type with its result replaced by
//! `(! [] Bool)` (`props::requires_def`).

use std::collections::HashSet;

use alang_syntax::{EffRow, Type as SType};
use rusqlite::{Connection, params};

use crate::db::{DbResult, Kind, internal};
use crate::hash::Hash;

pub(crate) const REQUIRES_TAG: &[u8] = b"alang-requires\0";

/// The names of every current spec row that is a requires row (A1): one query.
pub(crate) fn requires_rows(conn: &Connection) -> DbResult<HashSet<String>> {
    let mut stmt = conn
        .prepare_cached(
            "SELECT n.name FROM names n JOIN groups g ON g.hash = n.hash \
             WHERE n.kind = ?1 AND substr(g.bytes, 1, ?2) = ?3",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(
            params![Kind::Spec.as_str(), REQUIRES_TAG.len() as i64, REQUIRES_TAG],
            |r| r.get::<_, String>(0),
        )
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// Whether the stored group `hash` is a requires row's.
pub(crate) fn is_requires_group(conn: &Connection, hash: &Hash) -> DbResult<bool> {
    Ok(crate::db::group(conn, hash)?.is_some_and(|(_, b)| b.starts_with(REQUIRES_TAG)))
}

/// The spec type's quantifiers and the argument types of its outermost arrow, or `None` when it
/// is not a function type.
pub(crate) fn spec_arrow(ty: &SType) -> Option<(Vec<String>, &[SType])> {
    match ty {
        SType::Forall(vs, b) => {
            let (mut more, args) = spec_arrow(b)?;
            let mut out = vs.clone();
            out.append(&mut more);
            Some((out, args))
        }
        SType::Fun(args, _) => Some((Vec::new(), args)),
        _ => None,
    }
}

/// `ANN` (A1): the spec type with its `forall` kept and its outermost arrow's result replaced by
/// `(! [] Bool)`. `None` when the spec type is not a function type.
pub(crate) fn requires_annotation(ty: &SType) -> Option<SType> {
    let (vars, args) = spec_arrow(ty)?;
    let fun = SType::Fun(
        args.to_vec(),
        Box::new(SType::Eff(
            EffRow {
                labels: vec![],
                tail: None,
            },
            Box::new(SType::Con("Bool".into(), vec![])),
        )),
    );
    Some(if vars.is_empty() {
        fun
    } else {
        SType::Forall(vars, Box::new(fun))
    })
}
