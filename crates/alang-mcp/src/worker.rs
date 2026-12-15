//! One thread owns the codebase. Requests are closures run there one at a time (one writer),
//! on a large stack (deep source recurses in the checker), each under `catch_unwind`. A request
//! may answer later: its work then runs on the eval pool (C5 plan A1, B6), off the worker, and
//! may send a last step back to the worker's queue.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::{Arc, mpsc};
use std::time::Duration;

use alang_check::ProveConfig;
use alang_interp::Expansions;

use crate::breaks::Breaks;
use crate::debug::Sessions;
use crate::pool::Pool;
use alang_store::Codebase;
use alang_syntax::Diagnostic;
use serde_json::Value;

/// What a tool returns: a JSON result, or diagnostics.
pub type Reply = Result<Value, Vec<Diagnostic>>;

pub struct State {
    pub cb: Codebase,
    pub cache: Expansions,
    /// The codebase file's directory (for relative build outputs).
    pub dir: PathBuf,
    /// The codebase file, as given (a build must not overwrite it).
    pub path: PathBuf,
    /// Overrides every check's wall-clock budget (in define, update and `check`) when set.
    /// Read from `ALANG_CHECK_TIME_MS` when the worker starts; tests set it high so that a slow
    /// machine never turns a verdict into `unchecked`. It also sets the budget of an adequacy
    /// run.
    pub check_time: Option<Duration>,
    /// The proving settings of a `check` with `prove: true`; `None`: `ProveConfig::default()`.
    /// Tests set it (a longer per-property budget, or `solver: Some("none")`), since the
    /// environment cannot change in-process.
    pub prove: Option<ProveConfig>,
    /// The open debug sessions.
    pub debug: Sessions,
    /// The server's breakpoints, applied to every debug session (D2a B9).
    pub breaks: Breaks,
    /// Sends work back to this worker from off it (a pooled debug step typing a breakpoint
    /// condition, D2a B5).
    pub back: Back,
    /// Bumped by every change to the image ([`State::changed`]); a debug session started at
    /// another generation is stale (A20).
    pub generation: u64,
    /// The eval pool: where `Answer::Later` work runs.
    pub pool: Pool,
    /// The number of tool calls routed so far: the last one's `seq` (C5 plan, A8).
    pub seq: u64,
    /// `eval` and debug sessions may reach any host (`alang serve --allow-net`); otherwise
    /// only loopback (N4 plan A3, A20).
    pub allow_net: bool,
    /// The file policy of `eval` and debug sessions: confined to the image's directory unless
    /// the server runs with `alang serve --allow-fs` (F1 spec §7).
    pub fs: alang_interp::FsPolicy,
    /// The flag of the call being routed: a handler that runs code puts its run's (or its
    /// debug session's) `env_read` flag here, and `route` takes it, so the call's log line is
    /// redacted if an env var was read (F1 spec §6).
    pub redact: Option<Arc<std::sync::atomic::AtomicBool>>,
    /// Names of `def`s in define batches that failed, with the batch's first error (A1 D-2).
    /// In memory only.
    pub failed_defines: std::collections::HashMap<String, String>,
    /// Who the call being routed comes from, for its log line. Set by the MCP server before
    /// each routed call (BM1); `route` takes it, so it lasts one call and any other call logs
    /// the default (`null`s).
    pub log_meta: crate::log::Meta,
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
    /// expansion cache and makes every open debug session stale, freeing its program and
    /// snapshots at once (its next call still says `debug.stale`).
    pub fn changed(&mut self) {
        self.changed_keeping(None);
    }

    /// As `changed`, except that debug session `keep` (if any and open) stays usable: it moves
    /// to the new generation with its program and snapshots (`debug_redefine`'s commit, D2c
    /// A19, B12).
    pub fn changed_keeping(&mut self, keep: Option<u64>) {
        self.cache.clear();
        let was = self.generation;
        self.generation += 1;
        self.debug.free_stale(keep);
        if let Some(id) = keep {
            self.debug.move_to(id, was, self.generation);
        }
    }
}

/// What a request's job on the worker gives back (C5 plan A1).
pub enum Answer {
    /// The reply.
    Now(Reply),
    /// The reply comes from this, on a pool thread; the worker takes the next request.
    Later(Deferred),
}

/// Work a request hands to the pool: it runs off the worker.
pub type Deferred = Box<dyn FnOnce() -> Done + Send>;

/// How pooled work ends (C5 plan B6).
pub enum Done {
    /// The reply.
    Reply(Reply),
    /// A last step that needs the codebase (locating a fault): it goes to the back of the
    /// worker's queue, and its value is the reply.
    OnWorker(Box<dyn FnOnce(&mut State) -> Reply + Send>),
}

#[derive(Debug, Clone, Default)]
pub struct Options {
    /// The eval pool's size (default: `ALANG_EVAL_THREADS`, else `pool::default_slots`).
    /// `Some(0)` counts as unset: it falls back the same way.
    pub eval_slots: Option<usize>,
    /// [`State::allow_net`]: `eval` and debug sessions may reach any host, not just loopback.
    pub allow_net: bool,
    /// `eval` and debug sessions may use any path, not just those under the image's directory
    /// ([`State::fs`]).
    pub allow_fs: bool,
}

type Job = Box<dyn FnOnce(&mut State) -> Answer + Send>;
type ReplyTo = tokio::sync::oneshot::Sender<Reply>;
/// Work sent back to the worker by [`Back::call`].
type Run = Box<dyn FnOnce(&mut State) + Send>;

/// What the worker's queue carries.
pub(crate) enum Msg {
    Job(Job, ReplyTo),
    /// Work from [`Back::call`], answered on its own channel.
    Run(Run),
    /// The last `Worker` handle is gone: the worker thread ends (in `tools::dispatch`: the
    /// work it runs has finished).
    Stop,
}

/// The worker's thread name: [`Back::call`] must never run on it.
const WORKER_THREAD: &str = "alang-worker";

/// Runs work on the worker from off it, waiting for its value (D2a B5: a pooled debug step
/// typing a breakpoint condition). Never call it on the worker thread itself: the worker
/// would wait for work only it can run (a deadlock), so that panics instead.
/// `tools::dispatch`, which runs pooled work for tests and the CLI from inside a worker job,
/// runs it on a thread of its own and serves these calls meanwhile.
#[derive(Clone)]
pub struct Back {
    tx: mpsc::Sender<Msg>,
}

impl Back {
    /// Sends to `tx`, a queue that serves `Msg::Run`.
    pub(crate) fn new(tx: mpsc::Sender<Msg>) -> Back {
        Back { tx }
    }

    /// `f`'s value, run on the worker; `None` if the worker has stopped (or `f` panicked).
    pub fn call<T: Send + 'static>(
        &self,
        f: impl FnOnce(&mut State) -> T + Send + 'static,
    ) -> Option<T> {
        assert_ne!(
            std::thread::current().name(),
            Some(WORKER_THREAD),
            "`Back::call` on the worker thread would wait for itself"
        );
        let (tx, rx) = mpsc::channel();
        let run: Run = Box::new(move |st| {
            let _ = tx.send(f(st));
        });
        self.tx.send(Msg::Run(run)).ok()?;
        rx.recv().ok()
    }
}

/// Serves a [`Back::call`] on the worker, under `catch_unwind` as jobs are: a panic drops its
/// answer (the caller gets `None`) and makes every open debug session stale, as a crashed tool
/// does.
pub(crate) fn serve_run(st: &mut State, run: Run) {
    if catch_unwind(AssertUnwindSafe(|| run(st))).is_err() {
        st.changed();
    }
}

/// The handles' shared sender. The worker (and pooled work sending a last step back) holds
/// senders of its own, so the queue never closes by itself: the last handle stops it.
struct Inner {
    tx: mpsc::Sender<Msg>,
}

impl Drop for Inner {
    fn drop(&mut self) {
        let _ = self.tx.send(Msg::Stop);
    }
}

#[derive(Clone)]
pub struct Worker {
    inner: Arc<Inner>,
}

/// The worker thread's stack: the checker needs about 4 MB per 1000 levels of nesting. Runs
/// off the worker get the same ([`alang_interp::RUN_STACK`]).
pub const STACK: usize = alang_interp::RUN_STACK;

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

/// The `internal` reply for a caught panic.
pub(crate) fn crashed(p: &(dyn std::any::Any + Send)) -> Vec<Diagnostic> {
    internal(format!(
        "the server recovered from a crash: {}",
        panic_message(p)
    ))
}

/// Runs `job` on the worker. `route` catches a tool's panics itself (so that they are logged);
/// this catches the rest.
fn serve(st: &mut State, own: &mpsc::Sender<Msg>, job: Job, reply: ReplyTo) {
    let answer = catch_unwind(AssertUnwindSafe(|| job(st)))
        .unwrap_or_else(|p| Answer::Now(Err(crashed(&*p))));
    match answer {
        Answer::Now(r) => {
            let _ = reply.send(r);
        }
        Answer::Later(work) => {
            let own = own.clone();
            // The reply is handed over once the thread has started, so that it can still be
            // sent if the thread can't start (a failed spawn drops its closure).
            let (handoff, theirs) = mpsc::sync_channel::<ReplyTo>(1);
            let spawned = st.pool.spawn(move || {
                let Ok(reply) = theirs.recv() else {
                    return;
                };
                match catch_unwind(AssertUnwindSafe(work))
                    .unwrap_or_else(|p| Done::Reply(Err(crashed(&*p))))
                {
                    Done::Reply(r) => {
                        let _ = reply.send(r);
                    }
                    Done::OnWorker(last) => {
                        // If the worker has stopped, `reply` is dropped with the message.
                        let job: Job = Box::new(move |st| Answer::Now(last(st)));
                        let _ = own.send(Msg::Job(job, reply));
                    }
                }
            });
            match spawned {
                // The buffer holds it, so this never blocks.
                Ok(()) => {
                    let _ = handoff.send(reply);
                }
                Err(e) => {
                    // The call's log line is lost: `route` logs pooled work when it ends, and
                    // this work never ran.
                    let _ = reply.send(Err(internal(format!("cannot start a run: {e}"))));
                }
            }
        }
    }
}

/// Opens the image at `path`; a new one gets the std library from `std` (plan D4). If opening
/// or that install fails, the new file is removed again, so the next open finds no image and
/// retries (R12); the error says so. The image is new only if this call created its file
/// (atomically), so a concurrent opener of the same new path never removes it.
fn open_image(
    path: &std::path::Path,
    std: impl FnOnce() -> alang_store::Bundle,
) -> Result<Codebase, Diagnostic> {
    // Any other error (a missing directory, say) is left for `Codebase::open` to report.
    let fresh = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .is_ok();
    let first = match Codebase::open(path) {
        Ok(cb) if !fresh => return Ok(cb),
        Ok(mut cb) => match cb.install(&std(), None, crate::stdlib::BUILTIN) {
            Ok(_) => return Ok(cb),
            Err(ds) => ds
                .into_iter()
                .next()
                .unwrap_or_else(|| Diagnostic::new("internal", "the install gave no reason")),
        },
        Err(d) if !fresh => return Err(d),
        Err(d) => d,
    };
    let removed = ["", "-wal", "-shm", "-journal"].iter().all(|ext| {
        let mut p = path.as_os_str().to_owned();
        p.push(ext);
        match std::fs::remove_file(&p) {
            Ok(()) => true,
            Err(e) => e.kind() == std::io::ErrorKind::NotFound,
        }
    });
    let shown = path.display();
    let hint = if removed {
        format!("{shown} was not created; opening it again retries the install")
    } else {
        format!("{shown} was left without std: remove it, then open it again to retry")
    };
    let mut d = Diagnostic::new(
        first.code.clone(),
        format!(
            "cannot create the new image {shown} with the std library: {}",
            first.message
        ),
    )
    .hint(hint);
    d.path = first.path;
    Err(d)
}

impl Worker {
    /// Opens (or creates) the codebase at `path` on the worker thread.
    pub fn open(path: PathBuf) -> Result<Worker, Diagnostic> {
        Worker::open_with(path, Options::default())
    }

    /// `open`, with `opts`.
    pub fn open_with(path: PathBuf, opts: Options) -> Result<Worker, Diagnostic> {
        let (tx, rx) = mpsc::channel::<Msg>();
        let own = tx.clone();
        let (ready_tx, ready_rx) = mpsc::channel();
        std::thread::Builder::new()
            .name(WORKER_THREAD.into())
            .stack_size(STACK)
            .spawn(move || {
                let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
                let mut st = match open_image(&path, crate::stdlib::std_bundle) {
                    Ok(cb) => {
                        let _ = ready_tx.send(Ok(()));
                        // After the open, so a new image exists when its id is taken.
                        let fs = crate::tools::fs_policy(opts.allow_fs, &path, &dir);
                        State {
                            cb,
                            cache: Expansions::default(),
                            dir,
                            path: path.clone(),
                            check_time: check_time_from_env(),
                            prove: None,
                            debug: Sessions::default(),
                            breaks: Breaks::default(),
                            back: Back::new(own.clone()),
                            generation: 0,
                            pool: Pool::new(opts.eval_slots),
                            seq: 0,
                            allow_net: opts.allow_net,
                            fs,
                            redact: None,
                            failed_defines: Default::default(),
                            log_meta: Default::default(),
                        }
                    }
                    Err(d) => {
                        let _ = ready_tx.send(Err(d));
                        return;
                    }
                };
                for msg in rx {
                    match msg {
                        Msg::Job(job, reply) => serve(&mut st, &own, job, reply),
                        Msg::Run(run) => serve_run(&mut st, run),
                        Msg::Stop => break,
                    }
                }
            })
            .map_err(|e| Diagnostic::new("internal", format!("cannot start the worker: {e}")))?;
        ready_rx
            .recv()
            .map_err(|_| Diagnostic::new("internal", "the worker died"))??;
        Ok(Worker {
            inner: Arc::new(Inner { tx }),
        })
    }

    fn send(&self, f: Job) -> Result<tokio::sync::oneshot::Receiver<Reply>, Vec<Diagnostic>> {
        let (rtx, rrx) = tokio::sync::oneshot::channel();
        self.inner
            .tx
            .send(Msg::Job(f, rtx))
            .map_err(|_| internal("the worker is gone"))?;
        Ok(rrx)
    }

    /// Runs `f` on the worker and waits for its reply, which may come later from the pool.
    pub async fn request(&self, f: impl FnOnce(&mut State) -> Answer + Send + 'static) -> Reply {
        self.send(Box::new(f))?
            .await
            .unwrap_or_else(|_| Err(internal("the worker dropped the request")))
    }

    /// Blocking variant of `request`, for tests and the CLI.
    pub fn request_blocking(&self, f: impl FnOnce(&mut State) -> Answer + Send + 'static) -> Reply {
        self.send(Box::new(f))?
            .blocking_recv()
            .unwrap_or_else(|_| Err(internal("the worker dropped the request")))
    }

    /// Runs `f` on the worker and waits for its reply.
    pub async fn call(&self, f: impl FnOnce(&mut State) -> Reply + Send + 'static) -> Reply {
        self.request(move |st| Answer::Now(f(st))).await
    }

    /// Blocking variant for tests and the CLI.
    pub fn call_blocking(&self, f: impl FnOnce(&mut State) -> Reply + Send + 'static) -> Reply {
        self.request_blocking(move |st| Answer::Now(f(st)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::time::Duration;

    thread_local! {
        /// Dropped when its thread ends: a test's view of the worker thread's life.
        static ALIVE: RefCell<Option<mpsc::Sender<()>>> = const { RefCell::new(None) };
    }

    fn temp(name: &str) -> tempfile::TempDir {
        tempfile::Builder::new()
            .prefix(&format!("alang-mcp-{name}-"))
            .tempdir()
            .unwrap()
    }

    /// A receiver that disconnects when `w`'s thread ends.
    fn watch(w: &Worker) -> mpsc::Receiver<()> {
        let (tx, rx) = mpsc::channel();
        w.call_blocking(move |_| {
            ALIVE.with(|a| *a.borrow_mut() = Some(tx));
            Ok(Value::Null)
        })
        .unwrap();
        rx
    }

    #[test]
    fn the_worker_thread_ends_with_its_last_handle() {
        let dir = temp("stop");
        let w = Worker::open(dir.path().join("code.db")).unwrap();
        let alive = watch(&w);
        let other = w.clone();
        drop(w);
        // A handle remains: the worker still answers.
        assert_eq!(
            alive.recv_timeout(Duration::from_millis(200)),
            Err(mpsc::RecvTimeoutError::Timeout)
        );
        assert_eq!(
            other.call_blocking(|_| Ok(Value::Bool(true))).unwrap(),
            true
        );
        drop(other);
        assert_eq!(
            alive.recv_timeout(Duration::from_secs(30)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        );
    }

    #[test]
    fn later_work_replies_from_the_pool_or_from_the_worker() {
        let dir = temp("later");
        let w = Worker::open(dir.path().join("code.db")).unwrap();
        let r = w.request_blocking(|_| Answer::Later(Box::new(|| Done::Reply(Ok(Value::from(1))))));
        assert_eq!(r.unwrap(), 1);
        let r = w.request_blocking(|st| {
            st.generation = 7;
            Answer::Later(Box::new(|| {
                Done::OnWorker(Box::new(|st| Ok(Value::from(st.generation))))
            }))
        });
        assert_eq!(r.unwrap(), 7);
        // A panic in pooled work is an `internal` reply, and the worker carries on.
        let r = w.request_blocking(|_| Answer::Later(Box::new(|| panic!("pooled"))));
        assert!(r.unwrap_err()[0].message.contains("pooled"));
        let alive = watch(&w);
        drop(w);
        assert_eq!(
            alive.recv_timeout(Duration::from_secs(30)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        );
    }

    /// Pooled work runs work on the worker through `State::back` and gets its value; on the
    /// worker itself `Back::call` panics (it would wait for itself), and the job's caller gets
    /// an `internal` reply.
    #[test]
    fn pooled_work_calls_back_to_the_worker() {
        let dir = temp("back");
        let w = Worker::open(dir.path().join("code.db")).unwrap();
        let r = w.request_blocking(|st| {
            st.generation = 3;
            let back = st.back.clone();
            Answer::Later(Box::new(move || {
                Done::Reply(Ok(Value::from(back.call(|st| st.generation))))
            }))
        });
        assert_eq!(r.unwrap(), 3);
        let r = w.call_blocking(|st| Ok(Value::from(st.back.call(|st| st.generation))));
        assert!(r.unwrap_err()[0].message.contains("wait for itself"));
        // The worker carries on.
        assert_eq!(w.call_blocking(|_| Ok(Value::from(1))).unwrap(), 1);
    }

    /// A failed std install leaves no image behind, so the next open is of a new image again
    /// and retries the install (review R12).
    #[test]
    fn a_failed_std_install_is_retried_on_the_next_open() {
        let dir = temp("std-retry");
        let path = dir.path().join("code.db");
        let broken = || {
            let mut b = crate::stdlib::std_bundle();
            b.sources[0].source = "(def".into();
            b
        };
        let d = open_image(&path, broken).err().expect("the install fails");
        assert!(d.message.contains("std"), "{d:?}");
        assert!(
            d.hint.as_deref().is_some_and(|h| h.contains("again")),
            "{d:?}"
        );
        assert!(!path.exists(), "the half-made image is removed");
        let cb = open_image(&path, crate::stdlib::std_bundle).unwrap();
        assert!(
            cb.libs().unwrap().iter().any(|l| l.name == "std"),
            "std is installed on the retry"
        );
        drop(cb);
        // An existing image is never reinstalled into.
        let cb = open_image(&path, broken).unwrap();
        assert!(cb.libs().unwrap().iter().any(|l| l.name == "std"));
        drop(cb);
    }
}
