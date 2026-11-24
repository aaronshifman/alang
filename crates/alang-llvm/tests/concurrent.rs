#![allow(clippy::result_large_err)]

mod support;
use alang_interp::{Config, EvalOutcome, eval};
use support::*;

/// Sequential programs run as the root task under any number of workers, and deep recursion
/// still fits main's 1 GiB stack.
#[test]
fn sequential_programs_run_on_the_root_fiber() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def sum-to (fn (n) (if (<= n 0) 0 (+ n (sum-to (- n 1))))))\n\
         (def main (fn () (println (show (sum-to 1000000)))))",
    );
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("500000500000\n", "", 0)
        );
    }
}

/// A bad ALANG_THREADS falls back to the number of cores.
#[test]
fn bad_thread_counts_fall_back() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase("(def main (fn () (println \"hi\")))"));
    for bad in ["0", "-3", "lots", "100000"] {
        let r = run_with_env(&b.path, bad, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("hi\n", "", 0),
            "{bad}"
        );
    }
}

/// Overflowing the root fiber's stack hits its guard page, which every worker's own signal stack
/// reports, whichever worker runs the root.
#[test]
fn root_fiber_overflow_is_reported_on_any_worker() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase(
        "(def f (fn (n) (+ 1 (f n))))\n\
         (def main (fn () (let ((u (println \"before\")) (x (f 0))) unit)))",
    ));
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!((r.stdout.as_str(), r.code), ("before\n", 101), "{threads}");
        assert!(
            r.stderr
                .starts_with("error[eval.stack_overflow]: the call stack overflowed"),
            "{}",
            r.stderr
        );
    }
}

/// What the interpreter prints for `(main unit)`: stdout, or the fault code.
fn interp(c: &alang_store::Codebase) -> Result<String, String> {
    match eval(c, "(main unit)", &Config::default()) {
        Ok(e) => {
            assert_eq!(e.outcome, EvalOutcome::Value("unit".into()));
            Ok(e.stdout)
        }
        Err(ds) => Err(ds[0].code.to_string()),
    }
}

/// `src` prints the same natively (1, 2 and 8 workers, several runs each) as in the interpreter.
/// When `fresh` is given, that directory is emptied before every run, interpreter and native alike.
fn agrees_with(src: &str, fresh: Option<&std::path::Path>) -> String {
    let reset = || {
        if let Some(d) = fresh {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).unwrap();
        }
    };
    let c = codebase(src);
    reset();
    let want = interp(&c).unwrap_or_else(|code| panic!("interpreter faulted: {code}"));
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        for _ in 0..if threads == 1 { 1 } else { 5 } {
            reset();
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (want.as_str(), "", 0),
                "ALANG_THREADS={threads}: {src}"
            );
        }
    }
    want
}

fn agrees(src: &str) -> String {
    agrees_with(src, None)
}

fn agrees_in(src: &str, dir: &std::path::Path) -> String {
    agrees_with(src, Some(dir))
}

const LISTS: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def range (fn (i n) (if (>= i n) (Nil) (Cons i (range (+ i 1) n)))))\n\
    (def spawn-all (fn (s f xs) (match xs ((Nil) (Nil)) ((Cons x t) (Cons (spawn s (fn () (f x))) (spawn-all s f t))))))\n\
    (def await-all (fn (ts) (match ts ((Nil) (Nil)) ((Cons t r) (Cons (await t) (await-all r))))))\n\
    (def sum (fn (xs) (match xs ((Nil) 0) ((Cons x t) (+ x (sum t))))))\n";

#[test]
fn spawn_and_await() {
    if !have_clang() {
        return;
    }
    let out = agrees(&format!(
        "{LISTS}(def main (fn () (println (show (scope (fn (s) (sum (await-all (spawn-all s (fn (x) (* x x)) (range 0 1000))))))))))"
    ));
    assert_eq!(out, "332833500\n");
    agrees(
        "(def main (fn () (println (show (scope (fn (s) (await (spawn s (fn () (scope (fn (t) (+ 1 (await (spawn t (fn () 41)))))))))))))))",
    );
    // A finished task can be awaited after its scope; scopes wait for tasks nobody awaits.
    agrees(
        "(def main (fn () (let ((t (scope (fn (s) (spawn s (fn () 5)))))) (println (show (await t))))))",
    );
    agrees(
        "(def main (fn () (let ((n (scope (fn (s) (let ((a (spawn s (fn () (yield)))) (b (spawn s (fn () unit)))) 7))))) (println (show n)))))",
    );
}

/// With one worker, tasks run in spawn order (A10).
#[test]
fn one_worker_runs_tasks_in_order() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def p (fn (s x) (spawn s (fn () (println x)))))\n\
         (def main (fn () (scope (fn (s) (let ((a (p s \"a\")) (b (p s \"b\")) (c (p s \"c\"))) unit)))))",
    );
    let b = build_main(&c);
    for _ in 0..5 {
        let r = run_with_timeout(&b.path, 1, &here(), LIMIT);
        assert_eq!(r.stdout, "a\nb\nc\n");
    }
}

/// Fault codes agree with the interpreter, natively under 1 and 8 workers.
fn faults_alike(src: &str, code: &str) -> String {
    let c = codebase(src);
    assert_eq!(interp(&c), Err(code.to_string()), "interpreter: {src}");
    let b = build_main(&c);
    let mut msg = String::new();
    for threads in [1, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(r.code, 101, "{src}: {}", r.stderr);
        assert!(
            r.stderr.starts_with(&format!("error[{code}]: ")),
            "{src}: {}",
            r.stderr
        );
        msg = r.stderr;
    }
    msg
}

#[test]
fn task_faults() {
    if !have_clang() {
        return;
    }
    let m = faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (panic \"boom\"))))) 1))))) unit)))",
        "eval.panic",
    );
    assert_eq!(
        m,
        "error[eval.panic]: boom (in `main`) (in a task spawned in `main`)\n"
    );
    faults_alike(
        "(def main (fn () (let ((s (scope (fn (s) s))) (t (spawn s (fn () 1)))) unit)))",
        "scope.closed",
    );
    faults_alike(
        "(def main (fn () (let ((r (ref 0)) (x (scope (fn (s) (await (spawn s (fn () (ref-get r)))))))) unit)))",
        "task.not_sendable",
    );
    faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (await (spawn s (fn () (let ((r (ref 1))) (fn (u) (ref-get r)))))))))) unit)))",
        "task.not_sendable",
    );
    faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (await (spawn s (fn () (scope (fn (t) (let ((x (spawn t (fn () (/ 1 0))))) (sleep 5))))))))))) unit)))",
        "eval.div_by_zero",
    );
}

const PIPES: &str = "(def produce (fn (c i n) (if (>= i n) (close c) (let ((u (send c i))) (produce c (+ i 1) n)))))\n\
    (def total (fn (c acc) (match (recv c) ((None) acc) ((Some x) (total c (+ acc x))))))\n";

#[test]
fn channels() {
    if !have_clang() {
        return;
    }
    for cap in [0, 1, 4, 100] {
        let out = agrees(&format!(
            "{PIPES}(def main (fn () (let ((c (chan {cap}))) (println (show (scope (fn (s) (let ((p (spawn s (fn () (produce c 0 2000))))) (total c 0)))))))))"
        ));
        assert_eq!(out, "1999000\n");
    }
    // several senders and receivers on one channel
    let out = agrees(&format!(
        "{PIPES}(def snd (fn (c i n) (if (>= i n) unit (let ((u (send c i))) (snd c (+ i 1) n)))))\n\
         (def main (fn () (let ((c (chan 0)) (d (chan 3))) (println (show (scope (fn (s) \
           (let ((a (spawn s (fn () (scope (fn (t) (let ((x (spawn t (fn () (snd c 0 500)))) (y (spawn t (fn () (snd c 0 500))))) unit))))))\
                 (k (spawn s (fn () (let ((u (await a))) (close c)))))\
                 (q (spawn s (fn () (total c 0)))))\
             (+ (total c 0) (await q))))))))))"
    ));
    assert_eq!(out, "249500\n");
    // a buffered heap value left in a channel is released (the leak check runs on every test)
    agrees(
        "(data (Box a) (Box a))\n(def main (fn () (let ((c (chan 3)) (u (send c (Box 1))) (v (send c (Box 2))) (w (recv c))) (println (show w)))))",
    );
}

#[test]
fn channel_faults() {
    if !have_clang() {
        return;
    }
    faults_alike(
        "(def main (fn () (let ((c (chan -1))) unit)))",
        "chan.bad_capacity",
    );
    faults_alike(
        "(def main (fn () (let ((c (chan 1)) (u (close c)) (v (send c 1))) unit)))",
        "chan.closed",
    );
    faults_alike(
        "(def main (fn () (let ((c (chan 1)) (u (close c)) (v (close c))) unit)))",
        "chan.closed",
    );
    faults_alike(
        "(def main (fn () (let ((r (ref 1)) (c (chan 1)) (u (send c (fn (u) (ref-get r))))) unit)))",
        "task.not_sendable",
    );
    // the sendability check comes before the closed check, as in the interpreter
    faults_alike(
        "(def main (fn () (let ((r (ref 1)) (c (chan 1)) (u (close c)) (v (send c (fn (u) (ref-get r))))) unit)))",
        "task.not_sendable",
    );
}

#[test]
fn mutexes() {
    if !have_clang() {
        return;
    }
    let out = agrees(
        "(def spawn-n (fn (s n f) (if (<= n 0) unit (let ((t (spawn s f))) (spawn-n s (- n 1) f)))))\n\
         (def bump (fn (m k) (if (<= k 0) unit (let ((u (with-mutex m (fn (n) (Pair (+ n 1) unit))))) (bump m (- k 1))))))\n\
         (def main (fn () (let ((m (mutex 0)) (u (scope (fn (s) (spawn-n s 8 (fn () (bump m 2000)))))) \
           (n (with-mutex m (fn (n) (Pair n n))))) (println (show n)))))",
    );
    assert_eq!(out, "16000\n");
}

#[test]
fn mutex_faults() {
    if !have_clang() {
        return;
    }
    for body in [
        "(Pair n (println \"x\"))",
        "(Pair n (yield))",
        "(Pair (with-mutex m (fn (k) (Pair k k))) unit)",
        "(Pair n (scope (fn (s) unit)))",
    ] {
        faults_alike(
            &format!(
                "(def main (fn () (let ((m (mutex 0)) (x (with-mutex m (fn (n) {body})))) unit)))"
            ),
            "mutex.yield_while_locked",
        );
    }
    faults_alike(
        "(def main (fn () (let ((r (ref 1)) (m (mutex (fn (u) (ref-get r))))) unit)))",
        "task.not_sendable",
    );
    faults_alike(
        "(def main (fn () (let ((m (mutex (fn (u) 0))) (x (with-mutex m (fn (g) (let ((r (ref 5))) (Pair (fn (u) (ref-get r)) unit)))))) unit)))",
        "task.not_sendable",
    );
}

/// Every primitive that is a yield point checks the lock rule first (A9).
#[test]
fn every_yield_point_checks_the_lock_rule() {
    let rt = alang_llvm::RUNTIME_C;
    for (name, prim, _) in alang_lower::PRIMS {
        if !prim.yields() || prim.needs_cancellation() {
            continue;
        }
        let sym = format!("{prim:?}")
            .chars()
            .enumerate()
            .flat_map(|(i, c)| {
                let lower = c.to_ascii_lowercase();
                if c.is_ascii_uppercase() && i > 0 {
                    vec!['_', lower]
                } else {
                    vec![lower]
                }
            })
            .collect::<String>();
        let start = rt
            .find(&format!("W rt_p_{sym}("))
            .unwrap_or_else(|| panic!("no rt_p_{sym} for `{name}`"));
        let body = &rt[start..start + rt[start..].find("\n}").unwrap()];
        assert!(
            body.contains("yield_point(fid)"),
            "`{name}` (rt_p_{sym}) must call yield_point first"
        );
    }
}

#[test]
fn sleeping_tasks_overlap() {
    if !have_clang() {
        return;
    }
    let src = "(def spawn-n (fn (s n f) (if (<= n 0) unit (let ((t (spawn s f))) (spawn-n s (- n 1) f)))))\n\
        (def main (fn () (let ((c (chan 100)) \
          (u (scope (fn (s) (spawn-n s 8 (fn () (let ((v (sleep 500))) (send c 1))))))) \
          (v (close c))) (println (show (total c 0))))))";
    let src = format!("{PIPES}{src}");
    agrees(&src);
    let b = build_main(&codebase(&src));
    for threads in [1, 8] {
        let t = std::time::Instant::now();
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(r.stdout, "8\n");
        // serial would be 4000 ms; the margin absorbs a loaded machine
        assert!(
            t.elapsed() < std::time::Duration::from_millis(3500),
            "{threads}: {:?}",
            t.elapsed()
        );
    }
}

#[test]
fn file_io_from_many_tasks() {
    if !have_clang() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("alang-conc-files-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let d = dir.display();
    let src = format!(
        "{LISTS}(def len (fn (r) (match r ((Ok s) (string-length s)) ((Err e) -1000))))\n\
         (def one (fn (k) (let ((p (string-append \"{d}/f\" (show k))) \
            (a (write-file p \"abc\")) (b (append-file p (show k))) (n (len (read-file p))) \
            (i (match (file-info p) ((Ok (FileInfo size isdir mt)) size) ((Err e) -1)))) \
            (+ n i))))\n\
         (def main (fn () (let ((total (scope (fn (s) (sum (await-all (spawn-all s one (range 0 16))))))) \
            (l (match (list-dir \"{d}\") ((Ok a) (array-length a)) ((Err e) -1)))) \
            (println (show (Pair total l))))))"
    );
    // Each file holds "abc" then k: 3 + digits(k) bytes, read back and stat'ed: 2 * (40 + 30) = 140.
    assert_eq!(agrees_in(&src, &dir), "(Pair 140 16)\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A task blocked in read-line does not stop the others (it waits on the pool, not a worker).
#[test]
fn read_line_does_not_block_a_worker() {
    if !have_clang() {
        return;
    }
    // The root sleeps so the reader starts (and blocks) first; the second sleep flushes stdout.
    let src = "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (read-line)))) \
        (v (sleep 50)) (u (println \"other tasks run\")) (w (sleep 1))) (await t)))))) \
        (println (show x)))))";
    let b = build_main(&codebase(src));
    let mut child = std::process::Command::new(&b.path)
        .env("ALANG_THREADS", "1")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut out = child.stdout.take().unwrap();
    // The conversation runs on a thread; the watchdog below kills the child if it stalls, which
    // ends the conversation's reads too.
    let (tx, rx) = std::sync::mpsc::channel();
    let talk = std::thread::spawn(move || {
        use std::io::{Read, Write};
        // With one worker, the line below only appears if read-line released the worker.
        let mut buf = [0u8; 16];
        out.read_exact(&mut buf).unwrap();
        assert_eq!(&buf, b"other tasks run\n");
        stdin.write_all(b"hello\n").unwrap();
        drop(stdin);
        let mut rest = String::new();
        out.read_to_string(&mut rest).unwrap();
        assert_eq!(rest, "(Some \"hello\")\n");
        let _ = tx.send(());
    });
    let r = rx.recv_timeout(std::time::Duration::from_secs(60));
    if r == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
        let _ = child.kill();
        let _ = child.wait();
        let _ = talk.join();
        panic!("read-line blocked the only worker (killed after 60 s)");
    }
    // A failed assertion in the conversation surfaces here.
    if let Err(e) = talk.join() {
        let _ = child.kill();
        let _ = child.wait();
        std::panic::resume_unwind(e);
    }
    assert!(child.wait().unwrap().success());
}

#[test]
fn deadlocks_are_reported_like_the_interpreter() {
    if !have_clang() {
        return;
    }
    // The interpreter's message is the oracle for the text.
    for src in [
        "(def main (fn () (let ((c (chan 0)) (x (recv c))) unit)))",
        "(def consume (fn (c) (recv c)))\n\
         (def main (fn () (let ((c (chan 0)) (x (scope (fn (s) (let ((t (spawn s (fn () (consume c))))) (consume c)))))) unit)))",
    ] {
        let m = faults_alike(src, "deadlock");
        let want = eval(&codebase(src), "(main unit)", &Config::default()).unwrap_err()[0]
            .message
            .clone();
        assert!(
            want.starts_with("every task is blocked:\n  the main task waits for recv in `"),
            "{want}"
        );
        assert_eq!(m, format!("error[deadlock]: {want} (in `expr`)\n"));
    }
    faults_alike(
        "(def main (fn () (let ((c (chan 1)) (u (send c 1)) (v (send c 2))) unit)))",
        "deadlock",
    );
    // A task blocked in await on a task that waits forever.
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (x (scope (fn (s) (await (spawn s (fn () (recv c)))))))) unit)))",
        "deadlock",
    );
    // The last wake from the timer thread or the pool leads straight into a deadlock: the check
    // must still happen once the timer or request is no longer pending.
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (x (scope (fn (s) (await (spawn s (fn () (let ((u (sleep 5))) (recv c))))))))) unit)))",
        "deadlock",
    );
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (x (scope (fn (s) (await (spawn s (fn () (let ((u (file-info \"nope\"))) (recv c))))))))) unit)))",
        "deadlock",
    );
}

/// Sleeping tasks and pool requests are not deadlocks.
#[test]
fn timers_are_not_deadlocks() {
    if !have_clang() {
        return;
    }
    agrees(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (sleep 50))))) (await t)))))) (println \"done\"))))",
    );
}

#[test]
fn globals_shared_between_tasks() {
    if !have_clang() {
        return;
    }
    // 50 tasks race to read an expensive CAF: it is computed once, and all see the same value.
    agrees(&format!(
        "{LISTS}(def big (sum (range 0 200000)))\n\
         (def main (fn () (println (show (scope (fn (s) (sum (await-all (spawn-all s (fn (x) (+ x big)) (range 0 50))))))))))"
    ));
    // A CAF whose initializer prints runs it once, however many tasks wait for it.
    agrees(&format!(
        "{LISTS}(def slow (let ((u (println \"init\"))) (sum (range 0 100000))))\n\
         (def main (fn () (println (show (scope (fn (s) (sum (await-all (spawn-all s (fn (x) (+ x slow)) (range 0 20))))))))))"
    ));
    faults_alike(
        "(def g (scope (fn (s) (await (spawn s (fn () (+ 1 g)))))))\n(def main (fn () (let ((x g)) unit)))",
        "global.cyclic_init",
    );
    // A grandchild of the initializer counts too.
    faults_alike(
        "(def g (scope (fn (s) (await (spawn s (fn () (scope (fn (t) (await (spawn t (fn () (+ 1 g))))))))))))\n(def main (fn () (let ((x g)) unit)))",
        "global.cyclic_init",
    );
    faults_alike(
        "(def counter (ref 0))\n(def main (fn () (let ((x (scope (fn (s) (await (spawn s (fn () (ref-get counter)))))))) unit)))",
        "task.not_sendable",
    );
    // Also once the main task has computed it.
    faults_alike(
        "(def counter (ref 0))\n(def main (fn () (let ((u (ref-get counter)) (x (scope (fn (s) (await (spawn s (fn () (ref-get counter)))))))) unit)))",
        "task.not_sendable",
    );
    // the main task may still use a mutable global
    agrees(
        "(def counter (ref 0))\n(def main (fn () (let ((u (ref-set! counter 5))) (println (show (ref-get counter))))))",
    );
    // A task waiting for a global whose initializer blocks forever is part of a deadlock.
    let m = faults_alike(
        "(def c (the (Chan Int) (chan 0)))\n(def g (recv c))\n\
         (def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () g)))) (let ((u (sleep 20))) g)))))) unit)))",
        "deadlock",
    );
    assert!(m.contains("waits for a global's value"), "{m}");
}

/// Every interpreter concurrency corpus program prints its `.out` natively, under 1, 2 and 8
/// workers and many runs, and leaks nothing. Programs that cancel are refused until C4.
#[test]
fn concurrent_corpus_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let dir = here().join("../alang-interp/tests/concurrent");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
        .collect();
    paths.sort();
    let (mut ran, mut refused) = (0, 0);
    for p in &paths {
        let src = std::fs::read_to_string(p).unwrap();
        let expected = std::fs::read_to_string(p.with_extension("out")).unwrap();
        let c = codebase(&src);
        let out = std::env::temp_dir().join(format!("alang-cc-{}", std::process::id()));
        match alang_llvm::build(&c, "main", &out) {
            Err(ds) if ds[0].code == "build.unsupported" => {
                assert!(
                    src.contains("(timeout") || src.contains("(race") || src.contains("(cancel"),
                    "{}",
                    p.display()
                );
                refused += 1;
                continue;
            }
            Err(ds) => panic!("{}: {ds:#?}", p.display()),
            Ok(_) => {}
        }
        for threads in [1, 2, 8] {
            for _ in 0..if threads == 1 { 2 } else { 10 } {
                let r = run_with_timeout(&out, threads, &here(), LIMIT);
                assert_eq!(
                    (r.stdout.as_str(), r.stderr.as_str(), r.code),
                    (expected.as_str(), "", 0),
                    "{} with ALANG_THREADS={threads}",
                    p.display()
                );
            }
        }
        let _ = std::fs::remove_file(&out);
        ran += 1;
    }
    assert_eq!((ran, refused), (9, 1));
}
