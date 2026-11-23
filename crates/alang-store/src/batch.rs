//! Hashing a whole checked batch.

use crate::hash::Hash;

/// Where names from outside the batch live: `(group, index)` of a data type or definition.
pub trait Resolve {
    fn data(&self, name: &str) -> Option<(Hash, u32)>;
    fn term(&self, name: &str) -> Option<(Hash, u32)>;
}

/// A resolver that knows nothing (for self-contained batches).
pub struct NoExternal;

impl Resolve for NoExternal {
    fn data(&self, _: &str) -> Option<(Hash, u32)> {
        None
    }

    fn term(&self, _: &str) -> Option<(Hash, u32)> {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HashError {
    /// A name the batch refers to that neither the batch nor the resolver defines.
    Unresolved { kind: &'static str, name: String },
    /// A type variable or skolem in finalized Core (a checker bug).
    Unfinalized,
}
