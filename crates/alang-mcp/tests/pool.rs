//! Evals leave the worker (spec §7.2, C5 plan A1, A2, A8, A11, B6).
//!
//! Timings are generous: other processes load the machine, so the tests assert orderings and
//! lower bounds, and an upper bound only with a wide margin.

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use alang_interp::{Config, Halt, eval_with};
use alang_mcp::{Options, Reply, Worker, tools};
use serde_json::{Value, json};

static N: AtomicUsize = AtomicUsize::new(0);

struct Fx {
    dir: PathBuf,
    w: Worker,
}

impl Drop for Fx {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn fx(slots: usize) -> Fx {
    let dir = std::env::temp_dir().join(format!(
        "alang-mcp-pool-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let w = Worker::open_with(
        dir.join("code.db"),
        Options {
            eval_slots: Some(slots),
        },
    )
    .unwrap();
    Fx { dir, w }
}

impl Fx {
    /// A tool call routed as the server routes it: pooled work runs off the worker.
    fn call(&self, tool: &str, input: Value) -> Reply {
        let tool = tool.to_string();
        self.w
            .request_blocking(move |st| tools::route(st, &tool, input, Halt::new()))
    }

    /// `call` on another thread; join the handle for its reply and when it came.
    fn spawn(&self, tool: &str, input: Value) -> std::thread::JoinHandle<(Reply, Instant)> {
        let (w, tool) = (self.w.clone(), tool.to_string());
        std::thread::spawn(move || {
            let r = w.request_blocking(move |st| tools::route(st, &tool, input, Halt::new()));
            (r, Instant::now())
        })
    }

    /// Polls the worker until `ready` holds of `(running runs, queued runs, seq)`; panics after
    /// 30 s. Waiting on state, not a fixed sleep, keeps the tests sound on a loaded machine.
    fn until(&self, what: &str, ready: impl Fn(usize, usize, u64) -> bool) {
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            let s = self
                .w
                .call_blocking(|st| {
                    let slots = st.pool.slots();
                    Ok(json!([slots.running(), slots.queued(), st.seq]))
                })
                .unwrap();
            let n = |i: usize| s[i].as_u64().unwrap();
            if ready(n(0) as usize, n(1) as usize, n(2)) {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for {what}: {s}"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// Waits until `n` runs hold a slot.
    fn running(&self, n: usize) {
        self.until(&format!("{n} running"), |r, _, _| r == n);
    }

    fn log(&self) -> Vec<Value> {
        std::fs::read_to_string(self.dir.join("interactions.jsonl"))
            .unwrap_or_default()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect()
    }
}

/// `expr` after a real `ms`-millisecond sleep.
fn slow(expr: &str, ms: u64) -> Value {
    json!({"expr": format!("(let ((u (sleep {ms}))) {expr})"), "clock": "real", "timeout_ms": 60000})
}

#[test]
fn a_slow_eval_does_not_block_a_concurrent_view() {
    let f = fx(2);
    f.call("define", json!({"source": "(def x 1)"})).unwrap();
    let start = Instant::now();
    let slow_eval = f.spawn("eval", slow("x", 4000));
    f.running(1);
    f.call("view", json!({"name": "x"})).unwrap();
    let viewed = start.elapsed();
    let (r, done) = slow_eval.join().unwrap();
    assert_eq!(r.unwrap()["value"], "1");
    assert!(
        viewed < Duration::from_millis(3000),
        "view waited {viewed:?}"
    );
    assert!(done.duration_since(start) >= Duration::from_millis(4000));
}

#[test]
fn an_eval_sees_the_codebase_as_it_was_when_it_arrived() {
    let f = fx(2);
    f.call("define", json!({"source": "(def x 1)\n(def y (+ x 1))"}))
        .unwrap();
    let old = f.spawn("eval", slow("(+ x y)", 1500));
    // It has arrived (define was seq 1): its snapshot is taken.
    f.until("the eval to arrive", |_, _, seq| seq >= 2);
    f.call("update", json!({"name": "x", "source": "(def x 10)"}))
        .unwrap();
    assert_eq!(
        f.call("eval", json!({"expr": "(+ x y)"})).unwrap()["value"],
        "21"
    );
    assert_eq!(old.join().unwrap().0.unwrap()["value"], "3");
}

#[test]
fn runs_queue_for_slots_and_queue_time_is_not_running_time() {
    let f = fx(1);
    f.call(
        "define",
        json!({"source": "(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))"}),
    )
    .unwrap();
    let start = Instant::now();
    let first = f.spawn("eval", slow("1", 2500));
    f.running(1);
    // Well over 4096 steps (so the deadline is polled), and well under its 1000 ms of running
    // time; it queues for over 2 s behind `first`, and still must not time out.
    let second = f.spawn("eval", json!({"expr": "(count 20000)", "timeout_ms": 1000}));
    let (r2, t2) = second.join().unwrap();
    let (r1, _) = first.join().unwrap();
    assert_eq!(r2.unwrap()["value"], "0");
    r1.unwrap();
    assert!(t2.duration_since(start) >= Duration::from_millis(2500));
}

#[test]
fn log_lines_carry_seq_and_are_written_on_completion() {
    let f = fx(2);
    let a = f.spawn("eval", slow("1", 3000));
    f.running(1);
    f.call("eval", json!({"expr": "2"})).unwrap();
    a.join().unwrap().0.unwrap();
    let log = f.log();
    let evals: Vec<(u64, String)> = log
        .iter()
        .filter(|l| l["tool"] == "eval")
        .map(|l| {
            (
                l["seq"].as_u64().unwrap(),
                l["input"]["expr"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    // Completion order: the quick eval first. Arrival order (seq): the slow one first.
    assert_eq!(evals.len(), 2);
    assert_eq!(evals[0].1, "2");
    assert!(evals[0].0 > evals[1].0, "{evals:?}");
    for l in &log {
        assert!(l["seq"].is_u64() && l["duration_ms"].is_u64(), "{l}");
    }
}

#[test]
fn inline_dispatch_still_runs_everything_in_place() {
    // Tests and the CLI call `tools::dispatch` from inside a worker job.
    let f = fx(1);
    let r =
        f.w.call_blocking(|st| tools::dispatch(st, "eval", json!({"expr": "(+ 1 2)"})));
    assert_eq!(r.unwrap()["value"], "3");
}

#[test]
fn a_pooled_fault_is_located_as_an_eval_in_place_locates_it() {
    // The run faults off the worker; its diagnostic is rendered back on the worker (B6).
    let f = fx(2);
    f.call(
        "define",
        json!({"source": "(def boom (fn (x) (let ((u (println \"before\"))) (/ x 0))))\n\
                          (def outer (fn (x) (+ 1 (boom x))))"}),
    )
    .unwrap();
    let pooled = f.call("eval", json!({"expr": "(outer 1)"})).unwrap_err();
    let inline =
        f.w.call_blocking(|st| tools::dispatch(st, "eval", json!({"expr": "(outer 1)"})))
            .unwrap_err();
    let direct =
        f.w.call_blocking(|st| {
            eval_with(&st.cb, "(outer 1)", &Config::default(), &mut st.cache, None)
                .map(|_| json!(null))
        })
        .unwrap_err();
    assert_eq!(pooled, direct);
    assert_eq!(inline, direct);
    assert_eq!(pooled[0].code, "eval.div_by_zero");
    assert!(pooled[0].path.is_some(), "{pooled:#?}");
    let hint = pooled[0].hint.as_deref().unwrap();
    assert!(hint.contains("boom") && hint.contains("before"), "{hint}");
    // It is logged once, with its code, after the worker rendered it.
    let faults: Vec<Value> = f
        .log()
        .into_iter()
        .filter(|l| l["tool"] == "eval")
        .collect();
    assert_eq!(faults.len(), 2, "{faults:?}");
    assert!(
        faults
            .iter()
            .all(|l| l["errors"] == json!(["eval.div_by_zero"]))
    );
}

#[test]
fn a_halted_eval_answers_eval_cancelled_with_its_output_so_far() {
    let f = fx(1);
    let h = Halt::new();
    let (w, hh) = (f.w.clone(), h.clone());
    let t = std::thread::spawn(move || {
        w.request_blocking(move |st| {
            tools::route(
                st,
                "eval",
                json!({"expr": "(let ((u (println \"partial\"))) (sleep 60000))",
                       "clock": "real", "timeout_ms": 60000}),
                hh,
            )
        })
    });
    f.running(1);
    // A slot is held before the run's pre-run halt check: a halt landing in between would
    // cancel it before it prints. Give the run time to print and reach its sleep.
    std::thread::sleep(Duration::from_millis(200));
    h.request();
    let ds = t.join().unwrap().unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled");
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("partial"),
        "{ds:#?}"
    );
    let line = f.log().into_iter().find(|l| l["tool"] == "eval").unwrap();
    assert_eq!(line["errors"], json!(["eval.cancelled"]));
}

#[test]
fn a_queued_eval_cancelled_before_its_turn_never_runs() {
    let f = fx(1);
    let first = f.spawn("eval", slow("1", 3000));
    f.running(1);
    let h = Halt::new();
    let (w, hh) = (f.w.clone(), h.clone());
    let t = std::thread::spawn(move || {
        w.request_blocking(move |st| {
            tools::route(st, "eval", json!({"expr": "(println \"ran\")"}), hh)
        })
    });
    f.until("the second eval to queue", |_, q, _| q == 1);
    h.request();
    let ds = t.join().unwrap().unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled");
    assert!(ds[0].message.contains("before it started"), "{ds:#?}");
    first.join().unwrap().0.unwrap();
}

#[test]
fn mutations_ignore_a_halt() {
    let f = fx(1);
    let h = Halt::new();
    h.request();
    let r = f
        .w
        .request_blocking(move |st| tools::route(st, "define", json!({"source": "(def x 1)"}), h));
    assert!(r.is_ok(), "{r:?}");
}
