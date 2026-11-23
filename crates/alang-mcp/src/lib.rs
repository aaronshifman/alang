#![allow(clippy::result_large_err)]
//! The alang MCP server: a codebase worker, the tools agents call, and the interaction log.

pub mod log;
pub mod tools;
pub mod worker;

pub use worker::{Reply, State, Worker};
