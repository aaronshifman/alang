//! Native stress tests (spec §10): many tasks, many messages, shared RC, fiber stack overflow.

mod support;
use support::*;

const LISTS: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def range (fn (i n) (if (>= i n) (Nil) (Cons i (range (+ i 1) n)))))\n\
    (def spawn-all (fn (s f xs) (match xs ((Nil) (Nil)) ((Cons x t) (Cons (spawn (fn () (f x)) s) (spawn-all s f t))))))\n\
    (def await-all (fn (ts) (match ts ((Nil) (Nil)) ((Cons t r) (Cons (await t) (await-all r))))))\n\
    (def sum (fn (xs) (match xs ((Nil) 0) ((Cons x t) (+ x (sum t))))))\n";

/// Builds `src` and runs it under 8 workers and 1 worker (with the leak check), expecting `out`
/// on stdout, nothing on stderr, and exit status 0.
fn expect(src: &str, out: &str) {
    expect_under(src, out, &[8, 1]);
}

/// `expect` under each of `workers`.
fn expect_under(src: &str, out: &str, workers: &[usize]) {
    let b = build_main(&codebase(src));
    for &threads in workers {
        let t = std::time::Instant::now();
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        eprintln!("{threads} workers: {:?}", t.elapsed());
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            (out, "", 0),
            "{threads} workers"
        );
    }
}

#[test]
fn a_hundred_thousand_tasks() {
    if !have_clang() {
        return;
    }
    expect(
        &format!(
            "{LISTS}(def main (fn () (println (show (scope (fn (s) (sum (await-all (spawn-all s (fn (x) x) (range 0 100000))))))))))"
        ),
        "4999950000\n",
    );
}

#[test]
fn a_million_channel_messages() {
    if !have_clang() {
        return;
    }
    expect(
        "(def ping (fn (a b n) (if (<= n 0) (close a) (let ((u (send n a))) (match (recv b) ((None) unit) ((Some x) (ping a b (- n 1))))))))\n\
         (def pong (fn (a b k) (match (recv a) ((None) k) ((Some x) (let ((u (send x b))) (pong a b (+ k 1)))))))\n\
         (def main (fn () (let ((a (chan 0)) (b (chan 0)) \
           (k (scope (fn (s) (let ((p (spawn (fn () (ping a b 500000)) s))) (pong a b 0)))))) (println (show k)))))",
        "500000\n",
    );
}

/// N receivers parked on one channel and N sends cost O(N) wakeups, not O(N²) (F2): 8x the
/// receivers takes well under 64x the time. The bound is 100x: linear measured 9-17x, quadratic
/// 275x, and load stretches the long run more than the short one. Best of 3, one worker. Each
/// send waits for its receiver's ack, and with one worker tasks run FIFO (A10), so the sender runs again only after
/// every task its send woke has run: under wake_all, all the receivers still parked, which re-park.
#[test]
fn parked_receivers_wake_in_linear_time() {
    if !have_clang() {
        return;
    }
    let prog = |n: u64| {
        format!(
            "{LISTS}(def recv-one (fn (c ack) (match (recv c) ((None) 0) ((Some x) (let ((u (send 0 ack))) x)))))\n\
             (def spawn-n (fn (s c ack n acc) (if (<= n 0) acc \
               (spawn-n s c ack (- n 1) (Cons (spawn (fn () (recv-one c ack)) s) acc)))))\n\
             (def send-n (fn (c ack n) (if (<= n 0) unit (let ((u (send n c)) (a (recv ack))) (send-n c ack (- n 1))))))\n\
             (def sum-await (fn (ts acc) (match ts ((Nil) acc) ((Cons t r) (sum-await r (+ acc (await t)))))))\n\
             (def main (fn () (println (show (scope (fn (s) (let ((c (the (Chan Int) (chan 0))) \
               (ack (the (Chan Int) (chan 1))) (ts (spawn-n s c ack {n} (Nil))) (u (send-n c ack {n}))) \
               (sum-await ts 0))))))))"
        )
    };
    let time = |n: u64| {
        let b = build_main(&codebase(&prog(n)));
        (0..3)
            .map(|_| {
                let t = std::time::Instant::now();
                let r = run_with_timeout(&b.path, 1, &here(), LIMIT);
                assert_eq!(r.stdout, format!("{}\n", n * (n + 1) / 2), "{}", r.stderr);
                t.elapsed()
            })
            .min()
            .unwrap()
    };
    let (small, large) = (time(1000), time(8000));
    eprintln!(
        "1000 receivers: {small:?}, 8000: {large:?} ({:.1}x)",
        large.as_secs_f64() / small.as_secs_f64()
    );
    assert!(
        large < small * 100,
        "8x the receivers took {:.1}x the time ({small:?} vs {large:?})",
        large.as_secs_f64() / small.as_secs_f64()
    );
}

/// 8 tasks walk one large immutable tree at the same time: every inc and dec on it is atomic.
#[test]
fn a_shared_tree_under_eight_workers() {
    if !have_clang() {
        return;
    }
    expect(
        &format!(
            "{LISTS}(data Tree (Leaf Int) (Node Tree Tree))\n\
             (def build (fn (d) (if (<= d 0) (Leaf 1) (Node (build (- d 1)) (build (- d 1))))))\n\
             (def count (fn (t) (match t ((Leaf n) n) ((Node l r) (+ (count l) (count r))))))\n\
             (def again (fn (t k acc) (if (<= k 0) acc (again t (- k 1) (+ acc (count t))))))\n\
             (def main (fn () (let ((t (build 18))) \
               (println (show (scope (fn (s) (sum (await-all (spawn-all s (fn (x) (again t 10 0)) (range 0 8)))))))))))"
        ),
        &format!("{}\n", 8 * 10 * (1 << 18)),
    );
}

#[test]
fn stack_overflow_inside_a_task() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase(
        // Not `(+ 1 (f n))`: LLVM turns that into a constant-stack loop (P1 F4).
        "(def f (fn (n) (string-append \"x\" (f n))))\n\
         (def main (fn () (let ((x (scope (fn (s) (await (spawn (fn () (f 0)) s)))))) unit)))",
    ));
    for threads in [8, 1] {
        let t = std::time::Instant::now();
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        eprintln!("{threads} workers: {:?}", t.elapsed());
        assert_eq!(r.code, 101, "{threads} workers: {}", r.stderr);
        assert!(
            r.stderr.starts_with("error[eval.stack_overflow]"),
            "{threads} workers: {}",
            r.stderr
        );
    }
}

/// The concurrency corpus, many more times under 8 workers, to shake out races.
#[test]
fn the_corpus_under_repetition() {
    if !have_clang() {
        return;
    }
    let dir = here().join("../alang-interp/tests/concurrent");
    for name in [
        "pingpong",
        "counter",
        "tree",
        "caf",
        "workers",
        "pipeline",
        "cancels",
        "nested_timeouts",
        "races",
    ] {
        let p = dir.join(format!("{name}.alang"));
        let expected = std::fs::read_to_string(p.with_extension("out")).unwrap();
        let b = build_main(&codebase(&std::fs::read_to_string(&p).unwrap()));
        let t = std::time::Instant::now();
        for _ in 0..50 {
            let r = run_with_timeout(&b.path, 8, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (expected.as_str(), "", 0),
                "{name}"
            );
        }
        eprintln!("{name} x50: {:?}", t.elapsed());
    }
}

/// Runs `cmd` with its output discarded; true when it exits 0 within `limit` (it is killed
/// otherwise).
fn succeeds_within(cmd: &mut std::process::Command, limit: std::time::Duration) -> bool {
    use std::process::Stdio;
    let Ok(mut child) = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
    else {
        return false;
    };
    let start = std::time::Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(s)) => return s.success(),
            Ok(None) if start.elapsed() < limit => {
                std::thread::sleep(std::time::Duration::from_millis(10))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return false;
            }
        }
    }
}

/// Whether a trivial C program built with `-fsanitize=kind` compiles within 10 s and, when
/// `run`, also runs (exit 0) within 10 s. On macOS 26 with Apple clang 17, TSan segfaults and
/// ASan hangs even on this.
fn sanitizer_probe(kind: &str, run: bool) -> bool {
    let limit = std::time::Duration::from_secs(10);
    let Some(clang) = alang_llvm::find_clang() else {
        return false;
    };
    let dir = tempfile::Builder::new()
        .prefix(&format!("alang-san-{kind}-"))
        .tempdir()
        .unwrap();
    let src = dir.path().join("probe.c");
    let exe = dir.path().join("probe");
    std::fs::write(&src, "int main(void) { return 0; }\n").is_ok()
        && succeeds_within(
            std::process::Command::new(clang)
                .arg(format!("-fsanitize={kind}"))
                .arg(&src)
                .arg("-o")
                .arg(&exe),
            limit,
        )
        && (!run || succeeds_within(&mut std::process::Command::new(&exe), limit))
}

fn sanitizer_works(kind: &str) -> bool {
    sanitizer_probe(kind, true)
}

/// Sanitized builds compile and link wherever clang can build with the sanitizer at all, even
/// where the result can't run: this compiles the runtime's TSan fiber annotations.
#[test]
fn sanitized_builds_link() {
    if !have_clang() {
        return;
    }
    let src =
        std::fs::read_to_string(here().join("../alang-interp/tests/concurrent/pingpong.alang"))
            .unwrap();
    for kind in ["thread", "address"] {
        if !sanitizer_probe(kind, false) {
            sanitizer_skip(&format!("clang cannot build with -fsanitize={kind}"));
            continue;
        }
        let b = build_sanitized(&codebase(&src), kind);
        assert!(b.path.is_file(), "{kind}");
    }
}

/// With ALANG_SANITIZE=thread the stress programs run clean under ThreadSanitizer. Skipped where
/// a trivial sanitized binary doesn't run (macOS 26 with Apple clang 17 segfaults on hello
/// world; plan amendment A13): meant for Linux CI (scripts/sanitize-linux.sh).
#[test]
fn thread_sanitizer() {
    runs_clean_under("thread");
}

/// With ALANG_SANITIZE=address the stress programs run clean under AddressSanitizer, its leak
/// check included. Skipped where it doesn't run, as above.
#[test]
fn address_sanitizer() {
    runs_clean_under("address");
}

fn runs_clean_under(kind: &str) {
    if !have_clang() || !sanitizer_works(kind) {
        sanitizer_skip(&format!("-fsanitize={kind} does not run here"));
        return;
    }
    // N6 Task 12: `tls_stress` talks to the test kit's TLS echo server, started here in-process
    // (scripts/sanitize-linux.sh runs the `tls-echo` binary instead), and takes its port and a
    // file holding its CA's PEM as arguments.
    let ca = alang_tls_testkit::Ca::new("alang stress CA");
    let echo = alang_tls_testkit::serve(
        &ca.leaf(
            &["localhost", "127.0.0.1"],
            alang_tls_testkit::Validity::Good,
        ),
        alang_tls_testkit::Mode::Echo,
    );
    let pem_dir = tempfile::Builder::new()
        .prefix(&format!("alang-san-tls-{kind}-"))
        .tempdir()
        .unwrap();
    let pem = pem_dir.path().join("ca.pem");
    std::fs::write(&pem, &ca.pem).unwrap();
    let tls_args = vec![echo.port.to_string(), pem.display().to_string()];
    // False races inside the uninstrumented TLS archive (scripts/tsan.supp says which and why).
    let tsan_env = [(
        "TSAN_OPTIONS",
        format!(
            "suppressions={}",
            here().join("../../scripts/tsan.supp").display()
        ),
    )];
    let corpus = [
        "pingpong",
        "counter",
        "tree",
        "caf",
        "net_stress",
        "resolve_race",
        "tls_stress",
        "catch_stress",
    ]
    .map(|name| {
        let p = here().join(format!("../alang-interp/tests/concurrent/{name}.alang"));
        let src = std::fs::read_to_string(&p).unwrap();
        let args = if name == "tls_stress" {
            tls_args.clone()
        } else {
            vec![]
        };
        (
            name,
            src,
            std::fs::read_to_string(p.with_extension("out")).unwrap(),
            args,
        )
    });
    // V7 (Task 17): handlers in many tasks, and parks inside a body and a clause.
    let v7 = [
        (
            "handlers_in_many_tasks",
            many_handlers(),
            "328350000\n".to_string(),
            vec![],
        ),
        ("parks", PARKS.to_string(), "50\n".to_string(), vec![]),
    ];
    for (name, src, out, args) in corpus.into_iter().chain(v7) {
        let b = build_sanitized(&codebase(&src), kind);
        let r = run_with_args(&b.path, "8", &args, &tsan_env, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.code),
            (out.as_str(), 0),
            "{name}: {}",
            r.stderr
        );
        // Any report, and ASan's warning that false positives may follow.
        assert!(
            !r.stderr.contains("Sanitizer") && !r.stderr.contains("ASan is ignoring"),
            "{name}: {}",
            r.stderr
        );
    }
}

/// Cancellation storms: 20,000 parked tasks cancelled at once, and 2,000 timeouts expiring, all
/// leak-free (the leak check runs) under 1, 2 and 8 workers.
///
/// `started` is buffered: a rendezvous handshake would leave up to 20,000 tasks blocked in
/// `send` on one channel under 1 worker, and every `recv` wakes all of a channel's senders (as in
/// the interpreter), which is quadratic: about 95 s for the handshake alone.
#[test]
fn cancellation_storms() {
    if !have_clang() {
        return;
    }
    let storm = "(data (List a) (Nil) (Cons a (List a)))\n\
        (def spawn-n (fn (s n f) (if (<= n 0) (Nil) (Cons (spawn f s) (spawn-n s (- n 1) f)))))\n\
        (def cancel-all (fn (ts) (match ts ((Nil) unit) ((Cons t r) (let ((u (cancel t))) (cancel-all r))))))\n\
        (def take (fn (c n) (if (<= n 0) unit (let ((x (recv c))) (take c (- n 1))))))\n\
        (def main (fn () (let ((block (the (Chan Int) (chan 0))) (started (chan 20000)) \
          (u (scope (fn (s) (let ((ts (spawn-n s 20000 (fn () (let ((v (send 1 started))) (recv block))))) \
            (w (take started 20000))) (cancel-all ts)))))) (println \"ok\"))))";
    let timeouts = "(def go (fn (n k) (if (<= n 0) k (match (timeout 1 (fn () (sleep 60000))) ((None) (go (- n 1) (+ k 1))) ((Some x) (go (- n 1) k))))))\n\
        (def main (fn () (println (show (go 2000 0)))))";
    for (src, out) in [(storm, "ok\n"), (timeouts, "2000\n")] {
        let b = build_main(&codebase(src));
        for threads in [1, 2, 8] {
            let t = std::time::Instant::now();
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            eprintln!("{out:?} under {threads} workers: {:?}", t.elapsed());
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (out, "", 0),
                "{threads}"
            );
        }
    }
}

// V7 (Task 17): handlers mixed with tasks and cancellation, under 1, 2 and 8 workers.

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

/// `handlers_generators`' `collect` and `each`.
const GENERATORS: &str = "(effect (Yield a) (emit : (-> a Unit)))\n\
    (def each (fn (xs) (match xs ((Nil) unit) ((Cons x r) (let ((u (emit x))) (each r))))))\n\
    (def collect (fn (f) (handle (let ((u (f))) (Nil)) (emit (x k) (Cons (* x x) (k unit))))))\n";

/// A task that parks inside a handled body and inside its clause (handlers.rs).
const PARKS: &str = "(effect Ask (ask : (-> Int)))\n\
    (def go (fn (n acc) (if (<= n 0) acc (let ((u (sleep 1))) (go (- n 1) (+ acc (ask)))))))\n\
    (def main (fn () (println (show (scope (fn (s) (let ((ts (spawn (fn () (handle (go 50 0) \
    (ask (k) (let ((u (sleep 1))) (k 1))))) s))) (await ts))))))))";

/// 1,000 tasks, each collecting the squares of 0..100 under its own handler (U6).
fn many_handlers() -> String {
    format!(
        "{LISTS}{GENERATORS}(def main (fn () (println (show (scope (fn (s) (sum (await-all \
         (spawn-all s (fn (x) (sum (collect (fn () (each (range 0 100)))))) (range 0 1000))))))))))"
    )
}

#[test]
fn handlers_in_many_tasks() {
    if !have_clang() {
        return;
    }
    expect_under(&many_handlers(), "328350000\n", &[1, 2, 8]);
}

/// `handlers_loop`, with `n` handles instead of 10,000.
fn handle_loop(n: u64) -> String {
    format!(
        "{ASK}(def loop (fn (i acc) (if (>= i {n}) acc (loop (+ i 1) (+ acc (handle (ask) (ask (k) (k i))))))))\n\
         (def main (fn () (println (show (loop 0 0)))))"
    )
}

#[test]
fn handle_churn() {
    if !have_clang() {
        return;
    }
    expect_under(&handle_loop(1_000_000), "499999500000\n", &[1, 2, 8]);
}

#[test]
fn cancelling_tasks_with_suspended_continuations() {
    if !have_clang() {
        return;
    }
    // 2,000 tasks each park in a clause on `recv`, holding their `k` (as `handlers_cancel`), and
    // are all cancelled: every suspended body is unwound, leak-free (`run_with_timeout` sets
    // ALANG_CHECK_LEAKS=1). `started` is buffered, as in `cancellation_storms`.
    expect_under(
        &format!(
            "{ASK}(data (List a) (Nil) (Cons a (List a)))\n\
             (def spawn-n (fn (s n f) (if (<= n 0) (Nil) (Cons (spawn f s) (spawn-n s (- n 1) f)))))\n\
             (def cancel-all (fn (ts) (match ts ((Nil) unit) ((Cons t r) (let ((u (cancel t))) (cancel-all r))))))\n\
             (def take (fn (c n) (if (<= n 0) unit (let ((x (recv c))) (take c (- n 1))))))\n\
             (def worker (fn (c started) (handle (+ (ask) 1) (ask (k) (let ((v (send 1 started))) \
             (match (recv c) ((None) 0) ((Some v) (k v))))))))\n\
             (def main (fn () (let ((block (the (Chan Int) (chan 0))) (started (chan 2000)) \
             (u (scope (fn (s) (let ((ts (spawn-n s 2000 (fn () (worker block started)))) \
             (w (take started 2000))) (cancel-all ts)))))) (println \"done\"))))"
        ),
        "done\n",
        &[1, 2, 8],
    );
}

#[test]
fn deep_handler_chains() {
    if !have_clang() {
        return;
    }
    // 200 nested handlers, each clause forwarding to the next one out: natively 201 body fibers,
    // and every perform walks the chain.
    expect_under(
        &format!(
            "{ASK}(def nest (fn (d) (if (<= d 0) (ask) (handle (nest (- d 1)) (ask (k) (k (+ 1 (ask))))))))\n\
             (def main (fn () (println (show (handle (nest 200) (ask (k) (k 0)))))))"
        ),
        "200\n",
        &[1, 2, 8],
    );
}

#[test]
fn handlers_tasks_and_cancellation_mixed() {
    if !have_clang() {
        return;
    }
    // Task 16's review probes, against the interpreter. 300 tasks each nest a handler whose body
    // holds a scope with a sleeping task, hold a continuation (in a Ref) across a yield and then
    // across a sleep, and are cancelled mid-flight ... The review's `c2` stashed it in a Ref its
    // clause captured: cancelled at the clause's yield, that Ref, the continuation and its
    // handler record (which owns the clause) form a cycle, which leaks as cycles do (H31), and
    // natively the leak check counts it.
    assert_eq!(
        agrees(&format!(
            "{ASK}(data (L a) (Nil) (Cons a (L a)))\n\
             (data (Kk e) (Kk (-> Int (! e (Kk e)))) (Done Int))\n\
             (def inner (fn (i) (handle (scope (fn (s) (let ((t (spawn (fn () (sleep (* 3 i))) s)) (z (yield))) (+ (ask) 1)))) \
             (ask (k) (let ((u (sleep i))) (k 1))))))\n\
             (def w (fn (i) (let ((x (handle (+ (ask) (inner (% i 7))) (ask (k) (let ((q (ref (Kk k))) (y (yield))) (Kk k))) \
             (return (v) (Done v)))) (z (sleep (% i 5)))) (match x ((Done v) v) ((Kk f) 0)))))\n\
             (def spawnall (fn (s n acc) (if (<= n 0) acc (spawnall s (- n 1) (Cons (spawn (fn () (w n)) s) acc)))))\n\
             (def cancelall (fn (xs) (match xs ((Nil) unit) ((Cons t r) (let ((u (cancel t)) (y (yield))) (cancelall r))))))\n\
             (def main (fn () (let ((u (scope (fn (s) (let ((ts (spawnall s 300 (Nil))) (y (sleep 3))) (cancelall ts)))))) \
             (println \"done\"))))"
        )),
        "done\n"
    );
    // ... and 50 tasks, each with two nested handlers that yield inside a clause, spawned from
    // inside a handled body whose clause sleeps.
    assert_eq!(
        agrees(&format!(
            "{ASK}(effect Tell (tell : (-> Int Unit)))\n\
             (def sumask (fn (n acc) (if (<= n 0) acc (sumask (- n 1) (+ acc (ask))))))\n\
             (def kid (fn (v) (handle (handle (+ (sumask 100 0) (let ((u (tell v))) (ask))) (tell (x k) (+ x (k unit)))) \
             (ask (k) (let ((y (yield))) (k v))))))\n\
             (def body (fn (s n) (if (<= n 0) (ask) (let ((t (spawn (fn () (kid n)) s)) (a (ask)) (r (body s (- n 1))) (w (await t))) \
             (+ (+ a r) w)))))\n\
             (def main (fn () (println (show (handle (scope (fn (s) (body s 50))) (ask (k) (let ((u (sleep 1))) (k 1000))))))))"
        )),
        format!("{}\n", 51 * 1000 + (1..=50).map(|v| 102 * v).sum::<i64>())
    );
}

/// `handle` in a loop (spec §7, recorded, not gated): 1,000,000 handles natively under one
/// worker, and 100,000 through the interpreter, each less the same loop without a handle. Run
/// with `cargo test --release -p alang-llvm --test stress -- --ignored --nocapture handle_in_a_loop_timing`.
#[test]
#[ignore]
fn handle_in_a_loop_timing() {
    if !have_clang() {
        return;
    }
    let control = |n: u64| {
        format!(
            "(def loop (fn (i acc) (if (>= i {n}) acc (loop (+ i 1) (+ acc i)))))\n\
             (def main (fn () (println (show (loop 0 0)))))"
        )
    };
    let best_native = |src: &str| {
        let b = build_main(&codebase(src));
        (0..5)
            .map(|_| {
                let t = std::time::Instant::now();
                let r = run_with_timeout(&b.path, 1, &here(), LIMIT);
                assert_eq!(r.code, 0, "{}", r.stderr);
                t.elapsed()
            })
            .min()
            .unwrap()
    };
    let n = 1_000_000u64;
    let (h, c) = (best_native(&handle_loop(n)), best_native(&control(n)));
    println!(
        "native: {n} handles in {h:?} (control loop {c:?}): {:.1} ns per handle",
        (h.as_nanos() as f64 - c.as_nanos() as f64) / n as f64
    );
    let config = alang_interp::Config {
        max_steps: 1_000_000_000,
        timeout: std::time::Duration::from_secs(600),
        ..alang_interp::Config::default()
    };
    let best_interp = |src: &str| {
        let c = codebase(src);
        (0..3)
            .map(|_| {
                let t = std::time::Instant::now();
                alang_interp::eval(&c, "(main unit)", &config).unwrap();
                t.elapsed()
            })
            .min()
            .unwrap()
    };
    let n = 100_000u64;
    let (h, c) = (best_interp(&handle_loop(n)), best_interp(&control(n)));
    println!(
        "interpreter: {n} handles in {h:?} (control loop {c:?}): {:.1} ns per handle",
        (h.as_nanos() as f64 - c.as_nanos() as f64) / n as f64
    );
}
