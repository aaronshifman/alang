#![allow(clippy::result_large_err)]
//! The alang MCP server: a codebase worker, the tools agents call, and the interaction log.

pub mod debug;
pub mod log;
pub mod server;
pub mod stdlib;
pub mod tools;
pub mod tree;
pub mod worker;

pub use server::{AlangServer, INSTRUCTIONS, serve, serve_worker};
pub use worker::{Reply, State, Worker};
