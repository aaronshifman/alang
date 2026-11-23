//! One thread owns the codebase. Requests are closures run there one at a time (one writer),
//! on a large stack (deep source recurses in the checker), each under `catch_unwind`.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::mpsc;

use alang_interp::Expansions;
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
}

type Job = Box<dyn FnOnce(&mut State) -> Reply + Send>;

#[derive(Clone)]
pub struct Worker {
    tx: mpsc::Sender<(Job, tokio::sync::oneshot::Sender<Reply>)>,
}

const STACK: usize = 256 << 20;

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
                let mut st = match Codebase::open(&path) {
                    Ok(cb) => {
                        let _ = ready_tx.send(Ok(()));
                        State {
                            cb,
                            cache: Expansions::default(),
                            dir,
                        }
                    }
                    Err(d) => {
                        let _ = ready_tx.send(Err(d));
                        return;
                    }
                };
                for (job, reply) in rx {
                    let r = catch_unwind(AssertUnwindSafe(|| job(&mut st))).unwrap_or_else(|p| {
                        let msg = p
                            .downcast_ref::<String>()
                            .cloned()
                            .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                            .unwrap_or_else(|| "a panic".into());
                        Err(internal(format!(
                            "the server recovered from a crash: {msg}"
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
