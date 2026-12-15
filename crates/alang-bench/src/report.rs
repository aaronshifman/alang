//! Run results (Task 6 adds summaries, reports and `compare`).

use crate::score::Metrics;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RunResult {
    pub task: String,
    pub run: u32,
    pub completed: bool,
    /// None iff completed; else "checks_failed" | "turn_cap" | "time_cap" |
    /// "claude_exit:<code>" | "setup_failed: …" | "spawn_failed: …"
    pub cause: Option<String>,
    pub checks_passed: usize,
    pub checks_total: usize,
    pub check_failures: Vec<String>,
    pub metrics: Metrics,
    pub wall_ms: u64,
}
