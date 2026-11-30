//! N6 TLS natively, against the interpreter (the oracle; plan Task 5). Loopback only, against the
//! test PKI's servers (alang-tls-testkit). Every row runs natively under one worker and under
//! eight, and in the interpreter, with the same output.
#![allow(clippy::result_large_err)]

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_llvm::*;
use alang_store::Codebase;
use alang_tls_testkit::{Ca, Eku, Leaf, Mode, Validity, serve, serve_with};

static N: AtomicUsize = AtomicUsize::new(0);

fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping native TLS tests");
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
            "alang-tls-{}-{}",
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

/// Definitions every program uses: ok, connect to 127.0.0.1:PORT, then tls-connect as NAME with
/// CA (the interpreter tests' `defs`), plus `err-of` (a Result's error, shown).
fn defs(port: u16, ca: &Ca) -> String {
    format!(
        "(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic \"err\")))))\n\
         (def ca (Some (string->bytes \"{}\")))\n\
         (def dial (fn (name) (tls-connect name ca (ok (tcp-connect \"127.0.0.1\" {port})))))\n\
         (def read-all (fn (t acc) (match (tls-read 4096 t) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-all t (bytes-append acc b)))))))\n\
         (def read-n (fn (t n acc) (if (>= (bytes-length acc) n) (Ok acc) (match (tls-read 65536 t) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-n t n (bytes-append acc b))))))))\n\
         (def err-of (fn (r) (match r ((Ok x) \"ok\") ((Err e) (show e)))))\n",
        ca.pem_literal()
    )
}

fn good_leaf(ca: &Ca) -> Leaf {
    ca.leaf(&["localhost", "127.0.0.1"], Validity::Good)
}

/// A `main` printing each of `lines` (expressions of a showable type), after `defs`.
fn program(defs: &str, lines: &[String]) -> String {
    let body: String = lines
        .iter()
        .enumerate()
        .map(|(i, e)| format!(" (u{i} (println {e}))"))
        .collect();
    format!("{defs}(def main (fn () (let ({body}) unit)))")
}

// Task 3's case 1.
#[test]
fn handshake_then_echo() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let lines: Vec<String> = ["localhost", "127.0.0.1"]
        .iter()
        .map(|name| {
            format!(
                "(show (let ((t (ok (dial \"{name}\"))) (w (ok (tls-write #x\"68656c6c6f\" t))) (r (tls-read 5 t))) (Pair r (tls-info t))))"
            )
        })
        .collect();
    let out = same_output(&program(&defs(srv.port, &ca), &lines));
    assert_eq!(
        out,
        "(Pair (Ok #x\"68656c6c6f\") (Pair \"TLSv1.3\" \"\"))\n".repeat(2)
    );
}

// Task 3's case 2.
#[test]
fn each_tls_error() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let srv = serve(&leaf, Mode::Echo);
    let expired = serve(&ca.leaf(&["localhost"], Validity::Expired), Mode::Echo);
    let other = Ca::new("another CA");
    let foreign = serve(&good_leaf(&other), Mode::Echo);
    let client_auth = serve(
        &ca.leaf_eku(&["localhost"], Validity::Good, Eku::ClientAuth),
        Mode::Echo,
    );
    let plain = serve(&leaf, Mode::Plain);
    let at = |port: u16| {
        format!("(err-of (tls-connect \"localhost\" ca (ok (tcp-connect \"127.0.0.1\" {port}))))")
    };
    let lines = vec![
        "(err-of (dial \"other.example\"))".to_string(),
        at(expired.port),
        at(foreign.port),
        at(client_auth.port),
        at(plain.port),
        format!(
            "(err-of (let ((c (ok (tcp-connect \"127.0.0.1\" {}))) (x (tcp-close c))) (tls-connect \"localhost\" ca c)))",
            srv.port
        ),
    ];
    let out = same_output(&program(&defs(srv.port, &ca), &lines));
    let l: Vec<&str> = out.lines().collect();
    assert!(l[0].starts_with("(NameMismatch \""), "{out}");
    assert_eq!(l[1], "(Expired)", "{out}");
    assert_eq!(l[2], "(UntrustedRoot)", "{out}");
    assert!(l[3].starts_with("(BadCert \""), "{out}");
    assert!(l[4].starts_with("(Handshake \""), "{out}");
    assert_eq!(l[5], "(TlsNet (Closed))", "{out}");
}

// Task 3's case 3.
#[test]
fn setup_failures() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let conn = format!("(ok (tcp-connect \"127.0.0.1\" {}))", srv.port);
    let lines = vec![
        format!("(err-of (tls-connect \"localhost\" (Some #x\"00\") {conn}))"),
        "(err-of (dial \"\"))".to_string(),
        // A setup failure closes the Conn it took.
        format!("(show (let ((c {conn}) (t (tls-connect \"\" ca c))) (tcp-write #x\"01\" c)))"),
    ];
    let out = same_output(&program(&defs(srv.port, &ca), &lines));
    let l: Vec<&str> = out.lines().collect();
    assert!(l[0].starts_with("(BadCert \"extra-ca: "), "{out}");
    assert_eq!(l[1], "(Handshake \"invalid server name ``\")", "{out}");
    assert_eq!(l[2], "(Err (Closed))", "{out}");
    assert_eq!(l.len(), 3, "{out}");
}

// Task 3's case 4.
#[test]
fn truncation_is_reset_and_close_notify_is_eof() {
    if !have_clang() {
        return;
    }
    use std::io::{Read, Write};
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let trunc = serve(&leaf, Mode::Truncate);
    // Echo five bytes, then close_notify, then wait for the client to go.
    let notify = serve_with(&leaf, |_, s| {
        let mut five = [0u8; 5];
        if s.read_exact(&mut five).is_err() || s.write_all(&five).is_err() {
            return;
        }
        s.conn.send_close_notify();
        let _ = s.flush();
        let mut b = [0u8; 4096];
        while matches!(s.read(&mut b), Ok(n) if n > 0) {}
    });
    let d = defs(trunc.port, &ca);
    let lines = vec![
        "(show (let ((t (ok (dial \"localhost\"))) (w (ok (tls-write #x\"68656c6c6f\" t))) (r (tls-read 5 t))) (Pair r (tls-read 5 t))))".to_string(),
        format!(
            "(show (let ((t (ok (tls-connect \"localhost\" ca (ok (tcp-connect \"127.0.0.1\" {}))))) (w (ok (tls-write #x\"68656c6c6f\" t)))) (read-all t #x\"\")))",
            notify.port
        ),
    ];
    let out = same_output(&program(&d, &lines));
    assert_eq!(
        out,
        "(Pair (Ok #x\"68656c6c6f\") (Err (Reset)))\n(Ok #x\"68656c6c6f\")\n"
    );
}

// Task 3's case 11.
#[test]
fn the_conn_is_closed_after_tls_connect_but_keeps_its_addresses() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let p = srv.port;
    let lines = vec![format!(
        "(show (let ((c (ok (tcp-connect \"127.0.0.1\" {p}))) (t (ok (tls-connect \"localhost\" ca c))) (r (tcp-read 1 c)) (w (tcp-write #x\"01\" c))) (Pair (Pair r w) (match (conn-addrs c) ((Pair l (Pair h n)) n)))))"
    )];
    let out = same_output(&program(&defs(p, &ca), &lines));
    assert_eq!(
        out,
        format!("(Pair (Pair (Err (Closed)) (Err (Closed))) {p})\n")
    );
}

// Task 3's case 13.
#[test]
fn bad_read_sizes_fault_alike() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = defs(srv.port, &ca);
    for n in ["0", "1048577"] {
        faults_alike(
            &format!(
                "{d}(def main (fn () (let ((t (ok (dial \"localhost\"))) (r (tls-read {n} t))) unit)))"
            ),
            "net.bad_size",
        );
    }
}

/// Close, info after close, and writing or reading a closed TlsConn.
#[test]
fn a_closed_tls_conn_says_closed() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let lines = vec![
        "(show (let ((t (ok (dial \"localhost\"))) (x (tls-close t)) (y (tls-close t))) (Pair (tls-write #x\"01\" t) (Pair (tls-read 1 t) (tls-info t)))))".to_string(),
    ];
    let out = same_output(&program(&defs(srv.port, &ca), &lines));
    assert_eq!(
        out,
        "(Pair (Err (Closed)) (Pair (Err (Closed)) (Pair \"TLSv1.3\" \"\")))\n"
    );
}

/// A large write parks repeatedly and keeps its progress; reading it back crosses records.
#[test]
fn a_large_transfer_round_trips() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = format!(
        "{}(def dbl (fn (b n) (if (eq n 0) b (dbl (bytes-append b b) (- n 1)))))\n",
        defs(srv.port, &ca)
    );
    let lines = vec![
        "(show (scope (fn (s) (let ((t (ok (dial \"localhost\"))) (b (dbl #x\"0102030405060708\" 17)) (r (spawn (fn () (read-n t (bytes-length b) #x\"\")) s)) (w (tls-write b t)) (got (ok (await r)))) (Pair w (Pair (bytes-length got) (eq got b)))))))".to_string(),
    ];
    let out = same_output(&program(&d, &lines));
    assert_eq!(out, "(Pair (Ok unit) (Pair 1048576 true))\n");
}

#[test]
fn a_program_calling_tls_links() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let src = format!(
        "{}(def main (fn () (println (err-of (dial \"localhost\")))))",
        defs(1, &ca)
    );
    let c = codebase(&src);
    let p = Prog::build(&c);
    let size = std::fs::metadata(&p.path).unwrap().len();
    assert!(size > 1_000_000, "a TLS program is {size} bytes");
}

#[test]
fn tls_is_not_linked_without_tls() {
    if !have_clang() {
        return;
    }
    let c = codebase("(def main (fn () (println \"hello\")))");
    let p = Prog::build(&c);
    let size = std::fs::metadata(&p.path).unwrap().len();
    assert!(size < 1_000_000, "hello is {size} bytes");
}

/// Three clients at once over one scope, each echoing a distinct 64 KiB payload. Each reads the
/// echo in a task of its own while it writes, so the test never relies on the socket buffers
/// holding a whole payload.
#[test]
fn differential_echo_of_three_clients() {
    if !have_clang() {
        return;
    }
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = format!(
        "{}(def client (fn (k) (scope (fn (s) (let ((t (ok (dial \"localhost\"))) (b (bytes-from-array (array-new 65536 k))) (r (spawn (fn () (read-n t 65536 #x\"\")) s)) (w (ok (tls-write b t))) (got (ok (await r)))) (if (eq got b) (bytes-length got) -1))))))\n",
        defs(srv.port, &ca)
    );
    let lines = vec![
        "(show (scope (fn (s) (let ((a (spawn (fn () (client 1)) s)) (b (spawn (fn () (client 2)) s)) (c (spawn (fn () (client 3)) s)) \
           (ra (await a)) (rb (await b)) (rc (await c))) \
           (Pair (+ (if (> ra 0) 1 0) (+ (if (> rb 0) 1 0) (if (> rc 0) 1 0))) (+ ra (+ rb rc)))))))".to_string(),
    ];
    let out = same_output(&program(&d, &lines));
    assert_eq!(out, "(Pair 3 196608)\n");
}
