#![allow(clippy::result_large_err)]
//! The alang codebase store: content-addressed definitions (spec §4).

mod batch;
mod convert;
mod db;
mod decode;
mod encode;
mod group;
mod hash;
mod hir;
mod refs;

pub use batch::{HashError, HashedBatch, NoExternal, Resolve, hash_batch};
pub use db::{Kind, LogEntry, MemberRef};
pub use decode::{DecodeError, decode_data_group, decode_term_group};
pub use encode::{encode_data_group, encode_data_shape, encode_term_group, encode_term_shape};
pub use group::{HashedGroup, hash_data_group, hash_term_group};
pub use hash::Hash;
pub use hir::*;
