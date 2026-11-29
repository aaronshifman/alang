//! N4 sockets natively, against the interpreter (the oracle). Loopback only; listeners use port 0
//! and read the port back with listener-addr. Every row runs natively under one worker and under
//! eight.
#![allow(clippy::result_large_err)]

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_llvm::*;
use alang_store::Codebase;

static N: AtomicUsize = AtomicUsize::new(0);

fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping native net tests");
    }
    ok
}

/// Builds and runs `main` with `ALANG_THREADS=threads` and the leak check on.
fn native(c: &Codebase, threads: usize) -> (String, String, i32) {
    let (out, err, code, _) = Prog::build(c).run(threads, &[]);
    (out, err, code)
}

/// How long a native run may take before the watchdog kills it, so a hang fails the test.
const WATCHDOG: Duration = Duration::from_secs(30);

/// `main`, built into a directory of its own, which is removed on drop.
struct Prog {
    dir: std::path::PathBuf,
    path: std::path::PathBuf,
}

impl Prog {
    fn build(c: &Codebase) -> Prog {
        let dir = std::env::temp_dir().join(format!(
            "alang-net-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("prog");
        build(c, "main", &path).unwrap_or_else(|ds| panic!("{ds:#?}"));
        Prog { dir, path }
    }

    /// Runs the program with `ALANG_THREADS=threads`, the leak check and `env`: stdout, stderr,
    /// the exit code (-1 for a signal) and how long it ran. Past `WATCHDOG` it is killed, and
    /// stderr says so.
    fn run(&self, threads: usize, env: &[(&str, &str)]) -> (String, String, i32, Duration) {
        use std::io::Read;
        use std::process::Stdio;
        let start = std::time::Instant::now();
        let mut child = Command::new(&self.path)
            .env("ALANG_CHECK_LEAKS", "1")
            .env("ALANG_THREADS", threads.to_string())
            .envs(env.iter().copied())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let drain = |mut r: Box<dyn Read + Send>| {
            std::thread::spawn(move || {
                let mut v = Vec::new();
                let _ = r.read_to_end(&mut v);
                v
            })
        };
        let out = drain(Box::new(child.stdout.take().unwrap()));
        let err = drain(Box::new(child.stderr.take().unwrap()));
        let (status, killed) = loop {
            if let Some(st) = child.try_wait().unwrap() {
                break (st, false);
            }
            if start.elapsed() > WATCHDOG {
                let _ = child.kill();
                break (child.wait().unwrap(), true);
            }
            std::thread::sleep(Duration::from_millis(2));
        };
        let took = start.elapsed();
        let mut err = String::from_utf8_lossy(&err.join().unwrap()).into_owned();
        if killed {
            err.push_str(&format!("[watchdog: killed after {WATCHDOG:?}]"));
        }
        (
            String::from_utf8_lossy(&out.join().unwrap()).into_owned(),
            err,
            status.code().unwrap_or(-1),
            took,
        )
    }
}

impl Drop for Prog {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// `native` with extra environment variables, also returning how long the program ran. The
/// time includes the first launch of a fresh binary, which macOS checks before `main` runs (over
/// a second under load): bound it from below only, or warm the binary up first (`Prog::run`).
fn native_with(
    c: &Codebase,
    threads: usize,
    env: &[(&str, &str)],
) -> (String, String, i32, Duration) {
    Prog::build(c).run(threads, env)
}

fn codebase(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{ds:#?}"));
    c
}

fn config() -> Config {
    Config {
        timeout: Duration::from_secs(30),
        max_steps: 100_000_000,
        ..Config::default()
    }
}

/// The interpreter's stdout for `(main unit)`, which must return unit.
fn interp(c: &Codebase, src: &str) -> String {
    let r = eval(c, "(main unit)", &config()).unwrap_or_else(|d| panic!("{src}: {d:#?}"));
    assert_eq!(r.outcome, EvalOutcome::Value("unit".into()), "{src}");
    r.stdout
}

/// Runs `(main unit)` in the interpreter and natively under 1 and 8 workers, and asserts the
/// same output, exit 0 and an empty stderr. Returns the output.
fn same_output(src: &str) -> String {
    let c = codebase(src);
    let want = interp(&c, src);
    for threads in [1, 8] {
        let (out, err, code) = native(&c, threads);
        assert_eq!(
            (out.as_str(), err.as_str(), code),
            (want.as_str(), "", 0),
            "ALANG_THREADS={threads}: {src}"
        );
    }
    want
}

/// Like `same_output`, after replacing each port (a digit run after a space) with `N`: ports
/// differ per run.
fn same_shape(src: &str) -> String {
    let c = codebase(src);
    let want = ports(&interp(&c, src));
    for threads in [1, 8] {
        let (out, err, code) = native(&c, threads);
        assert_eq!(
            (ports(&out).as_str(), err.as_str(), code),
            (want.as_str(), "", 0),
            "ALANG_THREADS={threads}: {src}"
        );
    }
    want
}

fn ports(s: &str) -> String {
    let mut out = String::new();
    let mut after_space = false;
    let mut in_run = false;
    for ch in s.chars() {
        if ch.is_ascii_digit() && (after_space || in_run) {
            if !in_run {
                out.push('N');
                in_run = true;
            }
            continue;
        }
        in_run = false;
        after_space = ch == ' ';
        out.push(ch);
    }
    out
}

/// The fault `code` in both backends: the interpreter's diagnostic, and natively exit 101 with
/// the same first line (`error[code]: message (in `main`)`).
fn faults_alike(src: &str, code: &str) {
    let c = codebase(src);
    let ds = eval(&c, "(main unit)", &config()).unwrap_err();
    assert_eq!(ds[0].code, code, "interpreter: {src}");
    let (message, _) = ds[0]
        .message
        .split_once(" (in `")
        .unwrap_or_else(|| panic!("{src}: no location in {:?}", ds[0].message));
    let want = format!("error[{code}]: {message} (in `main`)");
    for threads in [1, 8] {
        let (_, err, status) = native(&c, threads);
        assert_eq!(status, 101, "ALANG_THREADS={threads}: {src}: {err}");
        assert_eq!(
            err.lines().next(),
            Some(want.as_str()),
            "ALANG_THREADS={threads}: {src}"
        );
    }
}

/// The interpreter tests' helpers (alang-interp/tests/net.rs), plus a three-connection server,
/// `count-last` (bytes read to EOF, and the last one) and `wloop` (writes until an error).
const ECHO: &str = "\
(def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))\n\
(def echo-one (fn (l) (match (tcp-accept l) ((Err e) unit) ((Ok c) (echo-loop c)))))\n\
(def echo-loop (fn (c) (match (tcp-read 4096 c) ((Err e) unit) ((Ok b) (if (eq (bytes-length b) 0) (let ((x (tcp-shutdown c))) unit) (match (tcp-write b c) ((Ok u) (echo-loop c)) ((Err e) unit)))))))\n\
(def read-all (fn (c acc) (match (tcp-read 4096 c) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-all c (bytes-append acc b)))))))\n\
(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))\n\
(def count-all (fn (c n) (match (tcp-read 65536 c) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok n) (count-all c (+ n (bytes-length b))))))))\n\
(def err-of (fn (r) (match r ((Ok x) \"ok\") ((Err e) (show e)))))\n\
(def count-last (fn (c n x) (match (tcp-read 65536 c) ((Err e) (Err e)) ((Ok b) (let ((k (bytes-length b))) (if (eq k 0) (Ok (Pair n x)) (count-last c (+ n k) (bytes-get (- k 1) b))))))))\n\
(def wloop (fn (c b) (match (tcp-write b c) ((Ok u) (wloop c b)) ((Err e) (show e)))))\n\
(def dbl (fn (b n) (if (eq n 0) b (dbl (bytes-append b b) (- n 1)))))\n\
(def serve-n (fn (l n) (if (eq n 0) unit (let ((u (echo-one l))) (serve-n l (- n 1))))))\n\
(def client (fn (port k) (let ((c (ok (tcp-connect \"127.0.0.1\" port))) (b (bytes-from-array (array-new 10240 k))) (w (ok (tcp-write b c))) (h (ok (tcp-shutdown c))) (r (ok (read-all c #x\"\")))) (if (eq r b) (bytes-length r) -1))))\n";

/// `(def main …)` printing `(show e)`, after the helpers.
fn main_showing(e: &str) -> String {
    format!("{ECHO}(def main (fn () (println (show {e}))))")
}

/// `(def main …)` printing `(show e)`, in both backends alike; returns the output.
fn shown(e: &str) -> String {
    same_output(&main_showing(e))
}

/// Binds `l` to a listener, `c` to a client conn and `sc` to the server side of it.
const PAIR: &str = "(l (ok (tcp-listen \"127.0.0.1\" 0))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (sc (ok (tcp-accept l)))";

#[test]
fn literals_resolve_and_print_like_rust() {
    if !have_clang() {
        return;
    }
    // Address text is Rust's Display: RFC 5952 with the IPv4-mapped form, and an IPv4-compatible
    // address in hex (inet_ntop would print `::1.2.3.4`).
    let hosts = [
        "127.0.0.1",
        "0.0.0.0",
        "::1",
        "::",
        "::ffff:1.2.3.4",
        "::ffff:127.0.0.1",
        "::1.2.3.4",
        "2001:db8::1",
        "2001:DB8:0:0:1:0:0:1",
        "1:0:0:2:0:0:0:3",
        "1:0:1:0:1:0:1:0",
        "0:0:1::",
        "fe80::1:2",
        "",
        "no such host",
        "a\\tb",
    ];
    let rows: Vec<String> = hosts
        .iter()
        .enumerate()
        .map(|(i, h)| format!("(u{i} (println (show (net-resolve \"{h}\"))))"))
        .collect();
    let long = "a".repeat(254);
    let out = same_output(&format!(
        "(def main (fn () (let ({} (z (println (show (net-resolve \"{long}\"))))) unit)))",
        rows.join(" ")
    ));
    assert!(out.starts_with("(Ok (array \"127.0.0.1\"))\n"), "{out}");
    assert!(out.contains("(Ok (array \"::102:304\"))"), "{out}");
}

#[test]
fn localhost_resolves_alike() {
    if !have_clang() {
        return;
    }
    use std::net::ToSocketAddrs;
    if ("localhost", 0u16).to_socket_addrs().is_err() {
        eprintln!("skipped: localhost doesn't resolve");
        return;
    }
    same_output("(def main (fn () (println (show (net-resolve \"localhost\")))))");
}

#[test]
fn connecting_by_name_reaches_a_loopback_listener() {
    if !have_clang() {
        return;
    }
    use std::net::ToSocketAddrs;
    let v4 = std::net::IpAddr::from([127, 0, 0, 1]);
    let resolves = ("localhost", 0u16)
        .to_socket_addrs()
        .is_ok_and(|mut a| a.any(|a| a.ip() == v4));
    if !resolves {
        eprintln!("skipped: localhost doesn't resolve to 127.0.0.1");
        return;
    }
    let out = shown(
        "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (c (tcp-connect \"localhost\" (port-of l))) (sc (ok (tcp-accept l)))) (match c ((Ok x) (match (conn-addrs x) ((Pair a (Pair h p)) (Pair h (eq p (port-of l)))))) ((Err e) (Pair (show e) false))))",
    );
    assert_eq!(out, "(Pair \"127.0.0.1\" true)\n");
}

#[test]
fn listening_reports_the_port_and_twice_is_addr_in_use() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (match (listener-addr l) ((Pair h p) (let ((r (match (tcp-listen h p) ((Ok m) \"bound twice\") ((Err e) (show e)))) (u (listener-close l))) (Pair h (Pair (> p 0) r)))))) ((Err e) (Pair (show e) (Pair false \"\"))))",
    );
    assert_eq!(out, "(Pair \"127.0.0.1\" (Pair true \"(AddrInUse)\"))\n");
}

#[test]
fn a_closed_listener_says_closed_and_keeps_its_address() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (a (listener-close l)) (b (listener-close l)) (r (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e))))) (match (listener-addr l) ((Pair h p) (Pair r (> p 0)))))",
    );
    assert_eq!(out, "(Pair \"(Closed)\" true)\n");
}

#[test]
fn a_closed_conn_says_closed() {
    if !have_clang() {
        return;
    }
    let out = shown(&format!(
        "(let ({PAIR} (x (tcp-close c)) (y (tcp-close c)) (r (tcp-read 10 c)) (w (tcp-write #x\"01\" c)) (h (tcp-shutdown c)) (z (tcp-close sc))) (Pair r (Pair w h)))"
    ));
    assert_eq!(
        out,
        "(Pair (Err (Closed)) (Pair (Err (Closed)) (Err (Closed))))\n"
    );
}

#[test]
fn echo_with_half_close() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn (fn () (echo-one l)) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (ok (tcp-write #x\"68656c6c6f\" c))) (h (ok (tcp-shutdown c)))) (read-all c #x\"\"))))",
    );
    assert_eq!(out, "(Ok #x\"68656c6c6f\")\n");
}

#[test]
fn a_peer_close_reads_as_eof() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn (fn () (match (tcp-accept l) ((Ok c) (tcp-close c)) ((Err e) unit))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) (tcp-read 10 c))))",
    );
    assert_eq!(out, "(Ok #x\"\")\n");
}

#[test]
fn a_large_write_parks_and_keeps_its_progress() {
    if !have_clang() {
        return;
    }
    // 16 MiB is more than a loopback socket buffers (Linux autotunes them to several MiB), so the
    // write parks part-way.
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn (fn () (count-all (ok (tcp-accept l)) 0)) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (ok (tcp-write (dbl #x\"61\" 24) c))) (h (ok (tcp-shutdown c)))) (await t))))",
    );
    assert_eq!(out, "(Ok 16777216)\n");
}

#[test]
fn connecting_to_a_port_nothing_listens_on_is_refused() {
    if !have_clang() {
        return;
    }
    // A port held by a connected socket, which nobody listens on, refuses (macOS lets a SYN to a
    // bound, non-listening socket time out). Holding the connection keeps the port taken.
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let held = std::net::TcpStream::connect(l.local_addr().unwrap()).unwrap();
    let port = held.local_addr().unwrap().port();
    let out = shown(&format!("(err-of (tcp-connect \"127.0.0.1\" {port}))"));
    assert_eq!(out, "\"(Refused)\"\n");
    drop((held, l));
}

#[test]
fn bad_hosts_are_not_found() {
    if !have_clang() {
        return;
    }
    let out = same_output(&format!(
        "{ECHO}(def main (fn () (let ((a (println (err-of (tcp-connect \"no such host\" 80)))) (b (println (err-of (tcp-listen \"\" 0))))) unit)))"
    ));
    assert_eq!(out, "(HostNotFound)\n(HostNotFound)\n");
}

#[test]
fn bad_ports_and_sizes_fault_alike() {
    if !have_clang() {
        return;
    }
    faults_alike(
        "(def main (fn () (let ((x (tcp-listen \"127.0.0.1\" 65536))) unit)))",
        "net.bad_port",
    );
    // The port is checked before the host (plan A11).
    faults_alike(
        "(def main (fn () (let ((x (tcp-connect \"no such host\" -1))) unit)))",
        "net.bad_port",
    );
    for n in ["0", "1048577"] {
        faults_alike(
            &format!("{ECHO}(def main (fn () (let ({PAIR} (r (tcp-read {n} c))) unit)))"),
            "net.bad_size",
        );
    }
}

#[test]
fn echo_server_and_client_agree() {
    if !have_clang() {
        return;
    }
    let out = same_output(&format!(
        "{ECHO}(def main (fn () (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (p (port-of l)) \
          (rs (scope (fn (s) (let ((srv (spawn (fn () (serve-n l 3)) s)) \
            (a (spawn (fn () (client p 1)) s)) (b (spawn (fn () (client p 2)) s)) (c (spawn (fn () (client p 3)) s)) \
            (ra (await a)) (rb (await b)) (rc (await c))) \
            (Pair (+ (if (> ra 0) 1 0) (+ (if (> rb 0) 1 0) (if (> rc 0) 1 0))) (+ ra (+ rb rc)))))))) \
          (println (show rs)))))"
    ));
    assert_eq!(out, "(Pair 3 30720)\n");
}

#[test]
fn eval_shows_the_same_conn_text() {
    if !have_clang() {
        return;
    }
    let out = same_shape(&format!(
        "{ECHO}(def main (fn () (let ({PAIR}) (println (show (conn-addrs c))))))"
    ));
    assert_eq!(
        out,
        "(Pair (Pair \"127.0.0.1\" N) (Pair \"127.0.0.1\" N))\n"
    );
}

#[test]
fn an_ipv6_listener_reports_its_address() {
    if !have_clang() {
        return;
    }
    if std::net::TcpListener::bind("[::1]:0").is_err() {
        eprintln!("skipped: no IPv6 loopback");
        return;
    }
    let out = same_shape(&format!(
        "{ECHO}(def main (fn () (let ((l (ok (tcp-listen \"::1\" 0))) (c (ok (tcp-connect \"::1\" (port-of l)))) (sc (ok (tcp-accept l)))) (println (show (Pair (listener-addr l) (conn-addrs sc)))))))"
    ));
    assert_eq!(
        out,
        "(Pair (Pair \"::1\" N) (Pair (Pair \"::1\" N) (Pair \"::1\" N)))\n"
    );
}

/// A `timeout` around a resolution ends on time (spec §3.3), as in the interpreter: with the
/// resolver slowed to 3 s, a connect and a lookup by name are withdrawn after 200 ms (the program
/// times itself: under 1.5 s), the process exits well before the delay (the abandoned pool
/// requests don't hold it up; measured on a warmed-up binary) and leaks nothing. No real DNS: `localhost` resolves locally, and
/// the timeout fires while the lookup is still delayed.
#[test]
fn a_timeout_withdraws_a_slow_resolution() {
    if !have_clang() {
        return;
    }
    let src = format!(
        "{ECHO}(def main (fn () (let ((t0 (now-ms)) (l (ok (tcp-listen \"127.0.0.1\" 0))) (p (port-of l)) (a (timeout 200 (fn () (match (tcp-connect \"localhost\" p) ((Ok x) true) ((Err e) false))))) (b (timeout 200 (fn () (match (net-resolve \"localhost\") ((Ok xs) (array-length xs)) ((Err e) -1))))) (t1 (now-ms)) (u (println (show (Pair a b))))) (println (show (< (- t1 t0) 1500))))))"
    );
    let c = codebase(&src);
    let r = eval(
        &c,
        "(main unit)",
        &Config {
            resolve_delay_ms: 3000,
            ..config()
        },
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(r.stdout, "(Pair (None) (None))\ntrue\n");
    // The first launch of a fresh binary is checked by macOS before `main` runs, which under
    // load took 1.5 to 6 s, so it is run once unmeasured. After that the wall clock measures
    // the run and its exit, which must not wait for the abandoned lookups.
    let prog = Prog::build(&c);
    prog.run(1, &[]);
    for threads in [1, 8] {
        let (out, err, code, took) = prog.run(threads, &[("ALANG_TEST_RESOLVE_DELAY_MS", "3000")]);
        assert_eq!(
            (out.as_str(), err.as_str(), code),
            (r.stdout.as_str(), "", 0),
            "ALANG_THREADS={threads}"
        );
        assert!(
            took < Duration::from_millis(3000),
            "ALANG_THREADS={threads}: {took:?}"
        );
    }
    // The delay is real: a lookup given time to finish waits it out.
    let c = codebase(&format!(
        "{ECHO}(def main (fn () (println (show (timeout 5000 (fn () (match (net-resolve \"localhost\") ((Ok xs) true) ((Err e) true))))))))"
    ));
    let (out, err, code, took) = native_with(&c, 8, &[("ALANG_TEST_RESOLVE_DELAY_MS", "300")]);
    assert_eq!((out.as_str(), err.as_str(), code), ("(Some true)\n", "", 0));
    assert!(took >= Duration::from_millis(300), "{took:?}");
}

/// An abandoned lookup is freed by the pool thread when it returns (the free path): the program
/// outlives the 300 ms delay, then exits 0 with nothing leaked, under 1 and 8 workers.
#[test]
fn an_abandoned_lookup_is_freed_when_it_returns() {
    if !have_clang() {
        return;
    }
    let src = format!(
        "{ECHO}(def main (fn () (let ((a (timeout 50 (fn () (match (net-resolve \"localhost\") ((Ok xs) 1) ((Err e) 2))))) (u (sleep 600))) (println (show a)))))"
    );
    let c = codebase(&src);
    let r = eval(
        &c,
        "(main unit)",
        &Config {
            resolve_delay_ms: 300,
            ..config()
        },
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(r.stdout, "(None)\n");
    for threads in [1, 8] {
        let (out, err, code, _) =
            native_with(&c, threads, &[("ALANG_TEST_RESOLVE_DELAY_MS", "300")]);
        assert_eq!(
            (out.as_str(), err.as_str(), code),
            ("(None)\n", "", 0),
            "ALANG_THREADS={threads}"
        );
    }
}

/// A deadlock after an abandoned lookup is reported once the lookup returns: the request keeps
/// `pending` above 0 until then, and its end brings it back to 0. The interpreter reports it at
/// once (its abandoned thread isn't a wait).
#[test]
fn a_deadlock_after_an_abandoned_lookup_is_reported() {
    if !have_clang() {
        return;
    }
    let src = format!(
        "{ECHO}(def main (fn () (let ((a (timeout 50 (fn () (match (net-resolve \"localhost\") ((Ok xs) 1) ((Err e) 2))))) (c (chan 1)) (v (match (recv c) ((Some x) (+ x 1)) ((None) 0)))) (println (show v)))))"
    );
    let c = codebase(&src);
    let cfg = Config {
        resolve_delay_ms: 300,
        ..config()
    };
    let ds = eval(&c, "(main unit)", &cfg).unwrap_err();
    assert_eq!(ds[0].code, "deadlock", "{ds:#?}");
    for threads in [1, 8] {
        let (_, err, code, took) =
            native_with(&c, threads, &[("ALANG_TEST_RESOLVE_DELAY_MS", "300")]);
        assert_eq!(code, 101, "ALANG_THREADS={threads}: {err}");
        assert!(
            err.starts_with("error[deadlock]: every task is blocked:"),
            "ALANG_THREADS={threads}: {err}"
        );
        assert!(
            took >= Duration::from_millis(250),
            "ALANG_THREADS={threads}: reported before the lookup returned ({took:?})"
        );
    }
}

// Busy, close and cancel, drop-closes (plan Task 4, Task 2 cases 5 to 9). Where one task must be
// parked before another acts, the other sleeps 50 ms first or waits on a chan (plan A24).

#[test]
fn a_second_reader_is_busy_but_a_writer_is_not() {
    if !have_clang() {
        return;
    }
    let out = shown(&format!(
        "(scope (fn (s) (let ({PAIR} (a (spawn (fn () (tcp-read 10 sc)) s)) (u (sleep 50)) (b (tcp-read 10 sc)) (w (tcp-write #x\"02\" sc)) (x (ok (tcp-write #x\"01\" c)))) (Pair b (Pair w (await a))))))"
    ));
    assert_eq!(out, "(Pair (Err (Busy)) (Pair (Ok unit) (Ok #x\"01\")))\n");
}

#[test]
fn a_second_accepter_is_busy() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (a (spawn (fn () (match (tcp-accept l) ((Ok c) true) ((Err e) false))) s)) (u (sleep 50)) (b (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e)))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) (Pair b (await a)))))",
    );
    assert_eq!(out, "(Pair \"(Busy)\" true)\n");
}

#[test]
fn closing_under_a_parked_read_says_closed() {
    if !have_clang() {
        return;
    }
    let out = shown(&format!(
        "(scope (fn (s) (let ({PAIR} (a (spawn (fn () (tcp-read 10 sc)) s)) (u (sleep 50)) (x (tcp-close sc)) (r (await a)) (w (tcp-write #x\"01\" sc)) (v (tcp-close c))) (Pair r w))))"
    ));
    assert_eq!(out, "(Pair (Err (Closed)) (Err (Closed)))\n");
}

#[test]
fn closing_under_a_parked_accept_says_closed() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (a (spawn (fn () (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e)))) s)) (u (sleep 50)) (x (listener-close l)) (r (await a)) (b (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e))))) (Pair r b))))",
    );
    assert_eq!(out, "(Pair \"(Closed)\" \"(Closed)\")\n");
}

#[test]
fn closing_under_a_parked_write_says_closed() {
    if !have_clang() {
        return;
    }
    // Nobody reads c1, so a 32 MiB write parks; the second conn shows the listener still works.
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (srv (spawn (fn () (let ((s1 (ok (tcp-accept l))) (s2 (ok (tcp-accept l))) (r (read-all s2 #x\"\")) (z (tcp-close s1))) r)) s)) (c1 (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (big (dbl #x\"61\" 25)) (b (spawn (fn () (let ((u (sleep 50))) (tcp-close c1))) s)) (r (tcp-write big c1)) (c2 (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (tcp-write #x\"02\" c2)) (h (tcp-shutdown c2)) (got (await srv))) (Pair r (Pair w got)))))",
    );
    assert_eq!(
        out,
        "(Pair (Err (Closed)) (Pair (Ok unit) (Ok #x\"02\")))\n"
    );
}

#[test]
fn cancelling_a_parked_read_leaves_the_conn_usable() {
    if !have_clang() {
        return;
    }
    let out = shown(&format!(
        "(let ({PAIR} (r (timeout 100 (fn () (tcp-read 10 sc)))) (w (ok (tcp-write #x\"01\" c)))) (Pair r (tcp-read 10 sc)))"
    ));
    assert_eq!(out, "(Pair (None) (Ok #x\"01\"))\n");
}

#[test]
fn cancelling_a_parked_accept_leaves_the_listener_usable() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (r (timeout 100 (fn () (match (tcp-accept l) ((Ok c) true) ((Err e) false))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (match (tcp-accept l) ((Ok x) true) ((Err e) false))) (v (tcp-close c))) (Pair r a))",
    );
    assert_eq!(out, "(Pair (None) true)\n");
}

#[test]
fn cancelling_a_parked_write_leaves_the_conn_usable() {
    if !have_clang() {
        return;
    }
    // The reader starts only after the cancelled write (the chan), so the write parks. Some of
    // it was sent; the next write's byte arrives last.
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (t (spawn (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (big (dbl #x\"61\" 25)) (r (timeout 200 (fn () (tcp-write big c)))) (q (send unit go)) (w (tcp-write #x\"02\" c)) (h (tcp-shutdown c)) (n (await t))) (Pair r (Pair w (match n ((Ok (Pair k x)) (Pair (> k 1) x)) ((Err e) (Pair false 0))))))))",
    );
    assert_eq!(out, "(Pair (None) (Pair (Ok unit) (Pair true 2)))\n");
}

/// The one-writer helpers of alang-interp/tests/net.rs: `slow-check` drains 64 KiB a read with
/// a 1 ms sleep after each, checking each read against the next slice of what it expects;
/// `retry-write` retries until it isn't Busy, yielding (`sleep 0`) between tries.
const WRITERS: &str = "\
(def slow-check (fn (c exp n) (match (tcp-read 65536 c) ((Err e) -2) ((Ok b) (let ((k (bytes-length b))) (if (eq k 0) n (if (> (+ n k) (bytes-length exp)) -1 (if (eq b (bytes-slice n (+ n k) exp)) (let ((u (sleep 1))) (slow-check c exp (+ n k))) -1))))))))\n\
(def retry-write (fn (c b k) (match (tcp-write b c) ((Ok u) (Pair k \"ok\")) ((Err (Busy)) (let ((u (sleep 0))) (retry-write c b (+ k 1)))) ((Err e) (Pair k (show e))))))\n";

/// A write holds its Conn's write slot from its start until it returns (plan A14, refined at
/// Task 13). A writes 32 MiB to a peer that drains it slowly, so it parks and is woken many
/// times; B starts once A is parked and retries 16 bytes until it isn't Busy. The peer reads
/// exactly A's bytes, then B's.
#[test]
fn a_write_holds_its_slot_until_it_returns() {
    if !have_clang() {
        return;
    }
    let out = same_output(&format!(
        "{ECHO}{WRITERS}(def main (fn () (println (show (scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (big (dbl #x\"61\" 25)) (bm (bytes-from-array (array-new 16 98))) (exp (bytes-append big bm)) (t (spawn (fn () (let ((sc (ok (tcp-accept l)))) (slow-check sc exp 0))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (b (spawn (fn () (let ((u (sleep 50))) (retry-write c bm 0))) s)) (a (tcp-write big c)) (r (await b)) (h (tcp-shutdown c)) (n (await t))) (Pair a (Pair (match r ((Pair k x) (Pair (> k 0) x))) (eq n (bytes-length exp)))))))))))"
    ));
    assert_eq!(out, "(Pair (Ok unit) (Pair (Pair true \"ok\") true))\n");
}

/// Cancelling a parked write frees its slot: B is Busy during it, and writes afterwards.
#[test]
fn cancelling_a_write_frees_its_slot() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (big (dbl #x\"61\" 25)) (t (spawn (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (spawn (fn () (timeout 200 (fn () (tcp-write big c)))) s)) (u (sleep 50)) (b1 (tcp-write #x\"02\" c)) (ra (await a)) (q (send unit go)) (b2 (tcp-write #x\"02\" c)) (h (tcp-shutdown c)) (n (await t))) (Pair b1 (Pair ra (Pair b2 (match n ((Ok (Pair k x)) (Pair (> k 1) x)) ((Err e) (Pair false 0)))))))))",
    );
    assert_eq!(
        out,
        "(Pair (Err (Busy)) (Pair (None) (Pair (Ok unit) (Pair true 2))))\n"
    );
}

/// `tcp-shutdown` takes no slot. Under a parked write it shuts the write side, which wakes the
/// writer; its next send fails, so the write ends in `(Reset)` (well before its timeout), with
/// the rest unsent. The peer reads what was sent, then EOF.
#[test]
fn shutting_down_under_a_parked_write_resets_it() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (big (dbl #x\"61\" 25)) (t (spawn (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (spawn (fn () (timeout 3000 (fn () (tcp-write big c)))) s)) (u (sleep 50)) (h (tcp-shutdown c)) (q (send unit go)) (ra (await a)) (n (await t))) (Pair h (Pair ra (match n ((Ok (Pair k x)) (> k 0)) ((Err e) false)))))))",
    );
    assert_eq!(out, "(Pair (Ok unit) (Pair (Some (Err (Reset))) true))\n");
}

#[test]
fn a_dropped_conn_reads_as_eof() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn (fn () (let ((c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) unit)) s)) (sc (ok (tcp-accept l)))) (tcp-read 10 sc))))",
    );
    assert_eq!(out, "(Ok #x\"\")\n");
}

/// A `timeout` around a read that never completes gives `(None)` after its time: at least
/// 250 ms and under 5 s, as the program measures it (process start-up under load would inflate a
/// wall-clock measurement), with nothing leaked. The client conn stays open past the read (it's
/// closed afterwards): dropped, the read would see EOF.
#[test]
fn a_timeout_ends_a_read_that_never_completes() {
    if !have_clang() {
        return;
    }
    let out = shown(&format!(
        "(let ({PAIR} (t0 (now-ms)) (r (timeout 300 (fn () (tcp-read 10 sc)))) (d (- (now-ms) t0)) (v (tcp-close c))) (Pair r (Pair (>= d 250) (< d 5000))))"
    ));
    assert_eq!(out, "(Pair (None) (Pair true true))\n");
}

/// Writing to a peer that closed ends in `(Reset)` (EPIPE or ECONNRESET), and SIGPIPE doesn't
/// kill the process.
#[test]
fn writing_to_a_closed_peer_is_reset() {
    if !have_clang() {
        return;
    }
    let out = shown(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn (fn () (tcp-close (ok (tcp-accept l)))) s)) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (u (sleep 50)) (big (dbl #x\"61\" 20))) (wloop c big))))",
    );
    assert_eq!(out, "\"(Reset)\"\n");
}
