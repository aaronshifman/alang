//! `requires` rows (V6): spec rows with their own tag, the calling convention that decides
//! which properties they filter, and the guard those properties are hashed with (A1, A3, A4).
//!
//! A requires row `target/RNAME` is a `Kind::Spec` row like a property, but its group bytes
//! start with [`REQUIRES_TAG`] and it takes no implementation parameter: its `(fn (x…) COND)` is
//! checked as a definition annotated `ANN`, the spec's type with its result replaced by
//! `(! [] Bool)` (`requires_def`).

use std::collections::HashSet;

use alang_syntax::{DefDecl, EffRow, Expr, Type as SType};
use rusqlite::{Connection, params};

use crate::db::{DbResult, Kind, internal};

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

/// What a spec's type gives its requires rows (A1): how many inputs they take (the argument count
/// of the type's outermost arrow) and the annotation `ANN` they are checked at.
pub(crate) struct RequiresShape {
    pub arity: usize,
    /// The spec type with its `forall` kept and its outermost arrow's result replaced by
    /// `(! [] Bool)`.
    pub ann: SType,
}

/// The shape of `ty`'s requires rows, or `None` when `ty` is not a function type.
pub(crate) fn requires_shape(ty: &SType) -> Option<RequiresShape> {
    fn arrow(ty: &SType, vars: &mut Vec<String>) -> Option<Vec<SType>> {
        match ty {
            SType::Forall(vs, b) => {
                vars.extend(vs.iter().cloned());
                arrow(b, vars)
            }
            SType::Fun(args, _) => Some(args.clone()),
            _ => None,
        }
    }
    let mut vars = Vec::new();
    let args = arrow(ty, &mut vars)?;
    let arity = args.len();
    let fun = SType::Fun(
        args,
        Box::new(SType::Eff(
            EffRow {
                labels: vec![],
                tail: None,
            },
            Box::new(SType::Con("Bool".into(), vec![])),
        )),
    );
    let ann = if vars.is_empty() {
        fun
    } else {
        SType::Forall(vars, Box::new(fun))
    };
    Some(RequiresShape { arity, ann })
}

/// What the definition a requires row is checked as is named after the row's name: `#` cannot
/// be written in a name, so the body can never refer to it (a self-reference is an unknown
/// variable, as in a property) and no hint suggests it.
const CHECKED_SUFFIX: &str = "#requires";

/// The name of the definition the requires row `row` (`target/RNAME`) is checked as.
pub(crate) fn checked_name(row: &str) -> String {
    format!("{row}{CHECKED_SUFFIX}")
}

/// The requires row a `checked_name` stands for, or `None` for any other name.
pub(crate) fn row_of_checked(name: &str) -> Option<&str> {
    name.strip_suffix(CHECKED_SUFFIX)
}

/// The definition the requires row `row` is checked as (A1): its body annotated with `ANN`,
/// under an unwritable name (`checked_name`). A definition rather than `(the ANN BODY)`, because
/// a polymorphic spec's `ANN` has a `forall`, which only a definition's type may have.
pub(crate) fn requires_def(row: &str, ann: SType, body: &Expr) -> DefDecl {
    DefDecl {
        name: checked_name(row),
        ann: Some(ann),
        body: body.clone(),
    }
}
