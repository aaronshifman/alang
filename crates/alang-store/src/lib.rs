//! The alang codebase store: content-addressed definitions (spec §4).

mod encode;
mod hash;
mod hir;

pub use encode::{encode_data_group, encode_data_shape, encode_term_group, encode_term_shape};
pub use hash::Hash;
pub use hir::*;
