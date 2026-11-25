//! One thread owns the codebase. Requests are closures run there one at a time (one writer),
//! on a large stack (deep source recurses in the checker), each under `catch_unwind`.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::mpsc;
use std::time::Duration;

use alang_interp::Expansions;

use crate::debug::Sessions;
use alang_store::Codebase;
use alang_syntax::Diagnostic;
use serde_json::Value;

/// What a tool returns: a JSON result, or diagnostics.
pub type Reply = Result<Value, Vec<Diagnostic>>;

pub struct State {
    pub cb: Codebase,
    pub cache: Expansions,
    /// The codebase file's directory (for the interaction log and relative build outputs).
    pub dir: PathBuf,
    /// The codebase file, as given (a build must not overwrite it).
    pub path: PathBuf,
    /// Overrides every check's wall-clock budget (in define, update and `check`) when set.
    /// Read from `ALANG_CHECK_TIME_MS` when the worker starts; tests set it high so that a slow
    /// machine never turns a verdict into `unchecked`. It also sets the budget of an adequacy
    /// run.
    pub check_time: Option<Duration>,
    /// The open debug sessions.
    pub debug: Sessions,
    /// Bumped by every change to the image ([`State::changed`]); a debug session started at
    /// another generation is stale (A20).
    pub generation: u64,
}

/// The environment variable that sets [`State::check_time`], in milliseconds.
pub const CHECK_TIME_VAR: &str = "ALANG_CHECK_TIME_MS";

fn check_time_from_env() -> Option<Duration> {
    std::env::var(CHECK_TIME_VAR)
        .ok()?
        .trim()
        .parse()
        .ok()
        .map(Duration::from_millis)
}

impl State {
    /// `default`, or the override in [`State::check_time`].
    pub fn check_budget(&self, default: Duration) -> Duration {
        self.check_time.unwrap_or(default)
    }

    /// Records a change to the image (or a cache that can no longer be trusted): drops the
    /// expansion cache and makes every open debug session stale.
    pub fn changed(&mut self) {
        self.cache.clear();
        self.generation += 1;
    }
}

type Job = Box<dyn FnOnce(&mut State) -> Reply + Send>;

#[derive(Clone)]
pub struct Worker {
    tx: mpsc::Sender<(Job, tokio::sync::oneshot::Sender<Reply>)>,
}

/// The worker thread's stack: the checker needs about 4 MB per 1000 levels of nesting.
pub const STACK: usize = 256 << 20;

/// A panic payload's message, when it has one.
pub(crate) fn panic_message(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "a panic".into())
}

fn internal(msg: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic::new("internal", msg)]
}

impl Worker {
    /// Opens (or creates) the codebase at `path` on the worker thread.
    pub fn open(path: PathBuf) -> Result<Worker, Diagnostic> {
        let (tx, rx) = mpsc::channel::<(Job, tokio::sync::oneshot::Sender<Reply>)>();
        let (ready_tx, ready_rx) = mpsc::channel();
        std::thread::Builder::new()
            .name("alang-worker".into())
            .stack_size(STACK)
            .spawn(move || {
                let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
                // A new image gets the embedded std library (plan D4).
                let fresh = !path.exists();
                let mut st = match Codebase::open(&path) {
                    Ok(mut cb) => {
                        if fresh
                            && let Err(ds) = cb.install(
                                &crate::stdlib::std_bundle(),
                                None,
                                crate::stdlib::BUILTIN,
                            )
                        {
                            let _ =
                                ready_tx.send(Err(ds.into_iter().next().unwrap_or_else(|| {
                                    Diagnostic::new("internal", "cannot install the std library")
                                })));
                            return;
                        }
                        let _ = ready_tx.send(Ok(()));
                        State {
                            cb,
                            cache: Expansions::default(),
                            dir,
                            path: path.clone(),
                            check_time: check_time_from_env(),
                            debug: Sessions::default(),
                            generation: 0,
                        }
                    }
                    Err(d) => {
                        let _ = ready_tx.send(Err(d));
                        return;
                    }
                };
                for (job, reply) in rx {
                    // `dispatch` catches a tool's panic itself (so that it is logged); this
                    // catches the rest.
                    let r = catch_unwind(AssertUnwindSafe(|| job(&mut st))).unwrap_or_else(|p| {
                        Err(internal(format!(
                            "the server recovered from a crash: {}",
                            panic_message(&*p)
                        )))
                    });
                    let _ = reply.send(r);
                }
            })
            .map_err(|e| Diagnostic::new("internal", format!("cannot start the worker: {e}")))?;
        ready_rx
            .recv()
            .map_err(|_| Diagnostic::new("internal", "the worker died"))??;
        Ok(Worker { tx })
    }

    /// Runs `f` on the worker and waits for its reply.
    pub async fn call(&self, f: impl FnOnce(&mut State) -> Reply + Send + 'static) -> Reply {
        let (rtx, rrx) = tokio::sync::oneshot::channel();
        if self.tx.send((Box::new(f), rtx)).is_err() {
            return Err(internal("the worker is gone"));
        }
        rrx.await
            .unwrap_or_else(|_| Err(internal("the worker dropped the request")))
    }

    /// Blocking variant for tests and the CLI.
    pub fn call_blocking(&self, f: impl FnOnce(&mut State) -> Reply + Send + 'static) -> Reply {
        let (rtx, rrx) = tokio::sync::oneshot::channel();
        if self.tx.send((Box::new(f), rtx)).is_err() {
            return Err(internal("the worker is gone"));
        }
        rrx.blocking_recv()
            .unwrap_or_else(|_| Err(internal("the worker dropped the request")))
    }
}
