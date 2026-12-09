//! std.http's server io shells. `files` (N7a plan Task 7, A22) on a real directory: a router
//! serving it is called directly through eval, with no sockets, on a tree under the system temp
//! dir (A36). The server (Task 9: http-serve, server-run, server-addr and the socket shell
//! internal.sock-io) on loopback: against the alang client in one eval, and against raw Rust
//! clients while the eval runs on a thread of its own, under seeds 0..3. Task 10: chunked
//! streaming (a Chunks body to HTTP/1.1 and 1.0, a fault mid-stream, HEAD) and the lingering close
//! after a refusal. N7b: effect-style handlers (http-handler) over sockets and in the native
//! session.

use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock, mpsc};
use std::time::{Duration, Instant};

use alang_interp::{Config, EvalOutcome, Expansions, Io, eval, eval_with};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// How long a wait that ends as soon as what it waits for arrives (a server's port, a response,
/// an eval) may take before the test fails: long, as the machine may be loaded (parallel test
/// runs). A wait that tests a timeout bounds it against the timeout it tests instead.
const WAIT: Duration = Duration::from_secs(120);

/// A fresh image with std installed: a snapshot of one installed once for the whole binary.
/// Installing std takes seconds (15 to 30 under a loaded machine); with every test and every
/// seed of `start` installing its own, the binary's 13 parallel installs were most of the load
/// and made the waits for a server's port time out.
fn image() -> Codebase {
    static BASE: OnceLock<Mutex<Codebase>> = OnceLock::new();
    let base = BASE.get_or_init(|| {
        let mut c = Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        Mutex::new(c)
    });
    // A test that panicked while snapshotting leaves the base as it was: snapshot only reads.
    let base = base.lock().unwrap_or_else(|e| e.into_inner());
    base.snapshot().unwrap()
}

fn value(c: &Codebase, src: &str) -> String {
    let cfg = Config {
        timeout: WAIT,
        ..Config::default()
    };
    match eval(c, src, &cfg)
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

/// A directory under the system temp dir, removed on drop.
fn scratch(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-std-http-server-{tag}-"))
        .tempdir()
        .unwrap()
}

/// Writes `bytes` to `rel` under `dir`, making its parent directories.
fn write(dir: &tempfile::TempDir, rel: &str, bytes: &[u8]) {
    let p = dir.path().join(rel);
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(p, bytes).unwrap();
}

/// An expression giving (Pair status (Pair headers body)) for `GET path`, served by a router
/// with `route` (a route expression using `(files ROOT)`, ROOT being `root`).
fn get(route: &str, root: &Path, path: &str) -> String {
    let route = route.replace("ROOT", &format!("{:?}", root.to_str().unwrap()));
    format!(
        "(use std.http)
         (let ((h (router-handler (routes (Cons {route} (Nil))))))
           (match (h (make-request \"GET\" {path:?} (Nil) #x\"\"))
             ((SrvResponse s hs (BodyFull b)) (Pair s (Pair hs b)))
             ((SrvResponse s hs (BodyChunks _)) (Pair s (Pair hs #x\"ff\")))))"
    )
}

const STATIC: &str = "(route-get \"/static/*rest\" (files ROOT))";

fn found(ctype: &str, hex: &str) -> String {
    format!("(Pair 200 (Pair (Cons (Pair \"Content-Type\" \"{ctype}\") (Nil)) #x\"{hex}\"))")
}

const NOT_FOUND: &str = "(Pair 404 (Pair (Cons (Pair \"Content-Type\" \"text/plain; charset=utf-8\") \
                         (Nil)) #x\"4e6f7420466f756e64\"))";

#[test]
fn files_serves_a_file_with_its_type() {
    let c = image();
    let t = scratch("serves");
    let root = t.path().join("public");
    write(&t, "public/app.css", b"body{}");
    write(&t, "public/img/Logo.PNG", &[0x89, 0x50, 0x00]);
    write(&t, "public/data.bin", b"\x01\x02");
    write(&t, "public/a b.txt", b"hi");
    let cases = [
        (
            "/static/app.css",
            found("text/css; charset=utf-8", "626f64797b7d"),
        ),
        ("/static/img/Logo.PNG", found("image/png", "895000")),
        (
            "/static/data.bin",
            found("application/octet-stream", "0102"),
        ),
        (
            "/static/a%20b.txt",
            found("text/plain; charset=utf-8", "6869"),
        ),
        // %2F decodes to a / that splits the rest like any other.
        ("/static/img%2FLogo.PNG", found("image/png", "895000")),
    ];
    for (path, want) in cases {
        assert_eq!(value(&c, &get(STATIC, &root, path)), want, "{path}");
    }
    // A root with a trailing slash, and a route with a literal before the rest.
    let slash = format!("{}/", root.to_str().unwrap());
    assert_eq!(
        value(&c, &get(STATIC, Path::new(&slash), "/static/app.css")),
        found("text/css; charset=utf-8", "626f64797b7d")
    );
    assert_eq!(
        value(
            &c,
            &get(
                "(route-get \"/v1/:ver/*rest\" (files ROOT))",
                &root,
                "/v1/9/data.bin"
            )
        ),
        found("application/octet-stream", "0102")
    );
}

#[test]
fn files_refuses_dot_dot_and_directories() {
    let c = image();
    let t = scratch("refuses");
    let root = t.path().join("public");
    write(&t, "secret.txt", b"secret");
    write(&t, "public/img/a.png", b"a");
    write(&t, "public/ok.txt", b"ok");
    for path in [
        "/static/../secret.txt",
        "/static/%2E%2E/secret.txt",
        "/static/%2e%2e%2Fsecret.txt",
        "/static/img%2F..%2F..%2Fsecret.txt",
        "/static/img/../../secret.txt",
        "/static/./ok.txt",
        "/static/img//a.png",
        "/static/img/a.png/",
        "/static/img",
        "/static/img/",
        "/static/",
        "/static",
        "/static/nope.txt",
        "/static/img%5Ca.png",
        "/static/ok.txt%00",
        // A path through a regular file (ENOTDIR).
        "/static/ok.txt/x",
    ] {
        assert_eq!(value(&c, &get(STATIC, &root, path)), NOT_FOUND, "{path}");
    }
    // The sanity case: the same router serves what is under root.
    assert_eq!(
        value(&c, &get(STATIC, &root, "/static/ok.txt")),
        found("text/plain; charset=utf-8", "6f6b")
    );
    // A route without a rest param gives files nothing to serve.
    assert_eq!(
        value(
            &c,
            &get("(route-get \"/ok.txt\" (files ROOT))", &root, "/ok.txt")
        ),
        NOT_FOUND
    );
}

/// A file the process may not read is 403 Forbidden (file-info succeeds, read-file-bytes gives
/// PermissionDenied). Skipped when running as root, which reads it anyway.
#[cfg(unix)]
#[test]
fn files_answers_403_for_an_unreadable_file() {
    use std::os::unix::fs::PermissionsExt;
    let c = image();
    let t = scratch("forbidden");
    let root = t.path().join("public");
    write(&t, "public/locked.txt", b"x");
    let locked = root.join("locked.txt");
    std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o000)).unwrap();
    if std::fs::read(&locked).is_ok() {
        return; // root
    }
    assert_eq!(
        value(&c, &get(STATIC, &root, "/static/locked.txt")),
        "(Pair 403 (Pair (Cons (Pair \"Content-Type\" \"text/plain; charset=utf-8\") (Nil)) \
         #x\"466f7262696464656e\"))"
    );
    std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o644)).unwrap();
}

/// `(files "")` serves the working directory (the tests run in the crate's directory), as
/// path-join "" REST is REST.
#[test]
fn files_with_an_empty_root_serves_the_working_directory() {
    let c = image();
    let hex: String = std::fs::read("Cargo.toml")
        .unwrap()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(
        value(&c, &get(STATIC, Path::new(""), "/static/Cargo.toml")),
        found("application/octet-stream", &hex)
    );
    assert_eq!(
        value(&c, &get(STATIC, Path::new(""), "/static/nope.toml")),
        NOT_FOUND
    );
}

/// Dotfiles are not served (the user's decision): any segment of the rest starting with "." is
/// 404, whether or not the file exists.
#[test]
fn files_refuses_dotfiles() {
    let c = image();
    let t = scratch("dotfiles");
    let root = t.path().join("public");
    write(&t, "public/.env", b"SECRET=1");
    write(&t, "public/.git/config", b"[core]");
    write(&t, "public/a/.hidden/b", b"b");
    write(&t, "public/.well-known/x", b"x");
    write(&t, "public/a/b.txt", b"ok");
    for path in [
        "/static/.env",
        "/static/.git/config",
        "/static/a/.hidden/b",
        "/static/.well-known/x",
        "/static/%2Eenv",
        "/static/a%2F.hidden%2Fb",
        "/static/.nope",
        "/static/...",
    ] {
        assert_eq!(value(&c, &get(STATIC, &root, path)), NOT_FOUND, "{path}");
    }
    assert_eq!(
        value(&c, &get(STATIC, &root, "/static/a/b.txt")),
        found("text/plain; charset=utf-8", "6f6b")
    );
}

/// files canonicalises root and the target with real-path, and serves only a target under root:
/// a symlink out of root (to a file, to a directory, dangling) is 404; one that stays inside, or
/// a root reached through a symlink, is served.
#[cfg(unix)]
#[test]
fn files_stays_inside_its_root() {
    use std::os::unix::fs::symlink;
    let c = image();
    let t = scratch("symlinks");
    let root = t.path().join("public");
    write(&t, "secret.txt", b"secret");
    write(&t, "outside/f", b"f");
    write(&t, "public-old/x.txt", b"x");
    write(&t, "public/ok.txt", b"ok");
    write(&t, "public/img/a.png", b"a");
    symlink(t.path().join("secret.txt"), root.join("leak")).unwrap();
    symlink("../secret.txt", root.join("leak-rel")).unwrap();
    symlink(t.path().join("outside"), root.join("d")).unwrap();
    // A sibling whose name has root's as a prefix: under "/…/public" by string, not by path.
    symlink(t.path().join("public-old"), root.join("old")).unwrap();
    symlink(t.path().join("missing.txt"), root.join("dangling")).unwrap();
    symlink("ok.txt", root.join("alias")).unwrap();
    symlink(root.join("img"), root.join("pics")).unwrap();
    for path in [
        "/static/leak",
        "/static/leak-rel",
        "/static/d/f",
        "/static/old/x.txt",
        "/static/dangling",
    ] {
        assert_eq!(value(&c, &get(STATIC, &root, path)), NOT_FOUND, "{path}");
    }
    assert_eq!(
        value(&c, &get(STATIC, &root, "/static/alias")),
        found("application/octet-stream", "6f6b")
    );
    assert_eq!(
        value(&c, &get(STATIC, &root, "/static/pics/a.png")),
        found("image/png", "61")
    );
    // A root that is itself a symlink: canonicalised too, so what is under it is served.
    let link = t.path().join("site");
    symlink(&root, &link).unwrap();
    assert_eq!(
        value(&c, &get(STATIC, &link, "/static/ok.txt")),
        found("text/plain; charset=utf-8", "6f6b")
    );
    assert_eq!(value(&c, &get(STATIC, &link, "/static/leak")), NOT_FOUND);
    // A symlink inside root to a dotfile, or into a dot-directory, under root: still a dotfile
    // (the canonical target's path below root is checked too).
    write(&t, "public/.env", b"SECRET=1");
    write(&t, "public/.hidden/x", b"x");
    symlink(".env", root.join("env-alias")).unwrap();
    symlink(".hidden/x", root.join("hidden-link")).unwrap();
    symlink(".hidden", root.join("hidden-dir")).unwrap();
    write(&t, "public/.git/config", b"[core]");
    symlink(".git", root.join("assets")).unwrap();
    for path in [
        "/static/env-alias",
        "/static/hidden-link",
        "/static/hidden-dir/x",
        "/static/assets/config",
    ] {
        assert_eq!(value(&c, &get(STATIC, &root, path)), NOT_FOUND, "{path}");
    }
    // A root under a dot-directory serves its ordinary files: only the part below root counts.
    write(&t, ".local/share/site/a.txt", b"ok");
    let dotted = t.path().join(".local/share/site");
    assert_eq!(
        value(&c, &get(STATIC, &dotted, "/static/a.txt")),
        found("text/plain; charset=utf-8", "6f6b")
    );
    // A missing root: nothing to serve.
    assert_eq!(
        value(&c, &get(STATIC, &t.path().join("nope"), "/static/ok.txt")),
        NOT_FOUND
    );
}

// ---------------------------------------------------------------- the server over sockets

const SEEDS: std::ops::Range<u64> = 0..3;

fn server_cfg(seed: u64) -> Config {
    Config {
        timeout: WAIT,
        max_steps: 200_000_000,
        seed,
        ..Config::default()
    }
}

/// The test app: a router whose handlers may use `n`, a Mutex Int (the count of /hit calls).
/// /peer answers the client's host:port; /echo/:id the id and the body; /say/:w the word;
/// /boom panics; /hit/* counts; /count reads the count; /sleep/:ms sleeps; /hold/:ms sends unit
/// on `entered` (a Chan of 64, bound with `n`: the handler has started), then sleeps; /big is
/// 1 MiB; /a and /a7 redirect (303 and 307) to /b, which answers its method and body. /stream
/// streams "ab", an empty piece and 300 x's through a Ref; /midfault streams "a", then panics ("mid");
/// /never streams from a producer that panics ("called") if it is ever called. Effect style
/// (http-handler, N7b): /r/stream answers as /stream does; /r/late writes "a", then sets a header
/// (an abort); /r/never commits its head with an empty write, then panics ("called") if it is
/// ever resumed; /r/slow writes "a", sleeps 1000 ms and writes "b"; /r/forever writes "a" every
/// 5 ms for about 500 s; /r/many writes "a" 20,000 times; /r/empty sets status 201 and a header
/// and never writes.
const APP: &str = "(router-handler (routes
  (Cons (route-get \"/peer\" (fn (req) (text 200 (match (req-peer req) ((Pair h p) (string-append h (string-append \":\" (from-int p))))))))
  (Cons (route-post \"/echo/:id\" (fn (req) (text 200 (string-append (unwrap-or \"\" (req-param \"id\" req)) (string-append \":\" (unwrap-or \"?\" (bytes->string (req-body req))))))))
  (Cons (route-get \"/say/:w\" (fn (req) (text 200 (unwrap-or \"\" (req-param \"w\" req)))))
  (Cons (route-get \"/boom\" (fn (req) (let ((u (panic \"boom\"))) (text 200 \"unreachable\"))))
  (Cons (route-any \"/hit/*rest\" (fn (req) (let ((u (with-mutex (fn (k) (Pair (+ k 1) unit)) n))) (text 200 \"hit\"))))
  (Cons (route-get \"/count\" (fn (req) (text 200 (from-int (with-mutex (fn (k) (Pair k k)) n)))))
  (Cons (route-get \"/sleep/:ms\" (fn (req) (let ((u (sleep (unwrap-or 0 (to-int (unwrap-or \"0\" (req-param \"ms\" req))))))) (text 200 \"slept\"))))
  (Cons (route-get \"/hold/:ms\" (fn (req) (let ((u (send unit entered))) (let ((v (sleep (unwrap-or 0 (to-int (unwrap-or \"0\" (req-param \"ms\" req))))))) (text 200 \"held\")))))
  (Cons (route-get \"/big\" (fn (req) (bytes 200 \"application/octet-stream\" (fold (fn (b i) (bytes-append b b)) #x\"61\" (range 0 20)))))
  (Cons (route-post \"/a\" (fn (req) (redirect 303 \"/b\")))
  (Cons (route-post \"/a7\" (fn (req) (redirect 307 \"/b\")))
  (Cons (route-any \"/b\" (fn (req) (text 200 (string-append (req-method req) (string-append \":\" (unwrap-or \"?\" (bytes->string (req-body req))))))))
  (Cons (route-get \"/stream\" (fn (req) (let ((left (ref (Cons #x\"6162\" (Cons #x\"\" (Cons (fold (fn (b i) (bytes-append b #x\"78\")) #x\"\" (range 0 300)) (Nil)))))))
    (stream 200 \"text/plain\" (fn () (match (ref-get left) ((Nil) (None)) ((Cons p more) (let ((u (ref-set! more left))) (Some p)))))))))
  (Cons (route-get \"/midfault\" (fn (req) (let ((k (ref 0)))
    (stream 200 \"text/plain\" (fn () (if (eq (ref-get k) 0) (let ((u (ref-set! 1 k))) (Some (string->bytes \"a\"))) (panic \"mid\")))))))
  (Cons (route-get \"/never\" (fn (req) (stream 200 \"text/plain\" (fn () (panic \"called\")))))
  (Cons (route-get \"/r/stream\" (http-handler (fn (req) (let ((u (set-header \"Content-Type\" \"text/plain\")) (u (write #x\"6162\")) (u (write #x\"\")))
    (write (fold (fn (b i) (bytes-append b #x\"78\")) #x\"\" (range 0 300)))))))
  (Cons (route-get \"/r/late\" (http-handler (fn (req) (let ((u (set-header \"Content-Type\" \"text/plain\")) (u (write #x\"61\"))) (set-header \"X\" \"1\")))))
  (Cons (route-get \"/r/never\" (http-handler (fn (req) (let ((u (set-header \"Content-Type\" \"text/plain\")) (u (write #x\"\"))) (panic \"called\")))))
  (Cons (route-get \"/r/slow\" (http-handler (fn (req) (let ((u (write #x\"61\")) (u (sleep 1000))) (write #x\"62\")))))
  (Cons (route-get \"/r/forever\" (http-handler (fn (req) (fold (fn (u i) (let ((v (write #x\"61\"))) (sleep 5))) unit (range 0 100000)))))
  (Cons (route-get \"/r/many\" (http-handler (fn (req) (fold (fn (u i) (write #x\"61\")) unit (range 0 20000)))))
  (Cons (route-get \"/r/empty\" (http-handler (fn (req) (let ((u (set-status 201))) (set-header \"X-E\" \"1\")))))
  (Nil)))))))))))))))))))))))))";

/// An eval that serves `app` (an expression that may use `n`) under `opts` on 127.0.0.1:0,
/// binds `base` ("http://127.0.0.1:PORT"), `port` and a client `cl`, gives `client`'s value,
/// then cancels the server.
fn with_client(opts: &str, app: &str, client: &str) -> String {
    format!(
        "(use std.http) (use std.net)
         (scope (fn (s) (match (tcp-listen \"127.0.0.1\" 0)
           ((Err e) (panic \"listen\"))
           ((Ok l) (let ((n (mutex 0)) (entered (chan 64)))
             (let ((srv (http-serve {opts} {app} l)))
               (let ((t (spawn (fn () (server-run srv)) s)))
                 (let ((port (match (server-addr srv) ((Pair _ p) p))) (cl (client-new unit)))
                   (let ((base (string-append \"http://127.0.0.1:\" (from-int port))))
                     (let ((r {client}))
                       (let ((u (cancel t))) r)))))))))))"
    )
}

/// The value and stderr of `src` under `seed`.
fn run(c: &Codebase, src: &str, seed: u64) -> (String, String) {
    let e = eval(c, src, &server_cfg(seed)).unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
    match e.outcome {
        EvalOutcome::Value(v) => (v, e.stderr),
        o => panic!("{src}: {o:?}\nstderr: {}", e.stderr),
    }
}

/// A response as (status, body), or the error.
fn status_body(call: &str) -> String {
    format!(
        "(match {call}
           ((Ok (HttpResponse s _ _ b)) (Right (Pair s (unwrap-or \"?\" (bytes->string b)))))
           ((Err e) (Left e)))"
    )
}

#[test]
fn keep_alive_serves_two_requests_on_one_connection() {
    let c = image();
    for seed in SEEDS {
        // /peer answers the client's address: the same port twice is the same connection.
        let src = with_client(
            "server-defaults",
            APP,
            &format!(
                "(let ((a {}) (b {})) (Pair (eq a b) (Pair a b)))",
                status_body("(get (string-append base \"/peer\") cl)"),
                status_body("(get (string-append base \"/peer\") cl)")
            ),
        );
        let (v, _) = run(&c, &src, seed);
        assert!(
            v.starts_with("(Pair true (Pair (Right (Pair 200 \"127.0.0.1:"),
            "seed {seed}: {v}"
        );
    }
}

#[test]
fn the_alang_client_gets_params_and_bodies() {
    let c = image();
    for seed in SEEDS {
        let src = with_client(
            "server-defaults",
            APP,
            &status_body(
                "(post (string-append base \"/echo/42\") \"text/plain\" (string->bytes \"hello\") cl)",
            ),
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Right (Pair 200 \"42:hello\"))",
            "seed {seed}"
        );
    }
}

#[test]
fn a_handler_fault_is_a_500_and_is_logged() {
    let c = image();
    for seed in SEEDS {
        let src = with_client(
            "server-defaults",
            APP,
            &format!(
                "(Pair {} {})",
                status_body("(get (string-append base \"/boom\") cl)"),
                status_body("(get (string-append base \"/say/next\") cl)")
            ),
        );
        let (v, err) = run(&c, &src, seed);
        assert_eq!(
            v, "(Pair (Right (Pair 500 \"Internal Server Error\")) (Right (Pair 200 \"next\")))",
            "seed {seed}"
        );
        assert!(
            err.contains("500 GET /boom: eval.panic: boom"),
            "seed {seed}: {err}"
        );
    }
}

#[test]
fn log_requests_prints_one_line_per_request() {
    let c = image();
    for seed in SEEDS {
        let src = with_client(
            "server-defaults",
            &format!("(log-requests {APP})"),
            &format!(
                "(Pair {} {})",
                status_body("(get (string-append base \"/say/a\") cl)"),
                status_body("(get (string-append base \"/nope?x=1\") cl)")
            ),
        );
        let (v, err) = run(&c, &src, seed);
        assert_eq!(
            v, "(Pair (Right (Pair 200 \"a\")) (Right (Pair 404 \"Not Found\")))",
            "seed {seed}"
        );
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(lines.len(), 2, "seed {seed}: {err}");
        assert!(lines[0].starts_with("GET /say/a 200 "), "{err}");
        assert!(lines[1].starts_with("GET /nope 404 "), "{err}");
        assert!(lines.iter().all(|l| l.ends_with("ms")), "{err}");
    }
}

/// The server's redirect against the client's Fetch rules (plan A38): a 303 after a POST is
/// followed with a GET and no body, a 307 keeps the POST and its body.
#[test]
fn the_alang_client_follows_server_redirects() {
    let c = image();
    for seed in SEEDS {
        let src = with_client(
            "server-defaults",
            APP,
            &format!(
                "(Pair {} {})",
                status_body(
                    "(post (string-append base \"/a\") \"text/plain\" (string->bytes \"x\") cl)"
                ),
                status_body(
                    "(post (string-append base \"/a7\") \"text/plain\" (string->bytes \"x\") cl)"
                )
            ),
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair (Right (Pair 200 \"GET:\")) (Right (Pair 200 \"POST:x\")))",
            "seed {seed}"
        );
    }
}

/// Console IO that hands each printed text to a channel (the port, as soon as it is printed)
/// and keeps stderr.
struct ChanIo {
    out: mpsc::Sender<String>,
    err: Arc<Mutex<String>>,
}

impl Io for ChanIo {
    fn print(&mut self, s: &str) {
        let _ = self.out.send(s.to_string());
    }
    fn eprint(&mut self, s: &str) {
        self.err.lock().unwrap().push_str(s);
    }
    fn read_line(&mut self) -> Result<Option<String>, String> {
        Ok(None)
    }
    fn args(&self) -> Vec<String> {
        Vec::new()
    }
}

/// A server running in an eval on a thread of its own, for raw Rust clients.
struct Live {
    port: u16,
    // None once stop has joined it.
    done: Option<std::thread::JoinHandle<String>>,
    err: Arc<Mutex<String>>,
}

/// Serves `app` (wrapped to answer /quit by ending the eval) under `opts`; the eval prints the
/// port, waits for /quit, cancels the server and gives the /hit count.
fn start(opts: &str, seed: u64) -> Live {
    let src = format!(
        "(use std.http) (use std.net)
         (scope (fn (s) (match (tcp-listen \"127.0.0.1\" 0)
           ((Err e) -1)
           ((Ok l) (let ((n (mutex 0)) (quit (chan 1)) (entered (chan 64)))
             (let ((app {APP}))
               (let ((srv (http-serve {opts} (fn (req) (if (eq (req-path req) \"/quit\") (let ((u (close quit))) (text 200 \"bye\")) (app req))) l)))
                 (let ((t (spawn (fn () (server-run srv)) s)))
                   (let ((u (println (from-int (match (server-addr srv) ((Pair _ p) p))))))
                     (let ((v (recv quit)))
                       (let ((w (cancel t))) (with-mutex (fn (k) (Pair k k)) n))))))))))))"
    );
    let (tx, rx) = mpsc::channel();
    let err = Arc::new(Mutex::new(String::new()));
    let err2 = Arc::clone(&err);
    let done = std::thread::spawn(move || {
        let c = image();
        let mut io = ChanIo { out: tx, err: err2 };
        let e = eval_with(
            &c,
            &src,
            &server_cfg(seed),
            &mut Expansions::default(),
            Some(&mut io),
        )
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
        match e.outcome {
            EvalOutcome::Value(v) => v,
            o => panic!("{o:?}"),
        }
    });
    let port = rx
        .recv_timeout(WAIT)
        .expect("the server's port")
        .trim()
        .parse()
        .unwrap();
    Live {
        port,
        done: Some(done),
        err,
    }
}

impl Live {
    fn connect(&self) -> TcpStream {
        let s = TcpStream::connect(("127.0.0.1", self.port)).unwrap();
        s.set_read_timeout(Some(WAIT)).unwrap();
        s
    }
    /// Asks the eval to end (GET /quit), best-effort.
    fn quit(&self) {
        if let Ok(mut s) = TcpStream::connect(("127.0.0.1", self.port)) {
            let _ = s.write_all(b"GET /quit HTTP/1.1\r\nHost: h\r\n\r\n");
        }
    }
    /// Ends the eval through /quit; the /hit count and stderr.
    fn stop(mut self) -> (String, String) {
        self.quit();
        let v = self.done.take().unwrap().join().unwrap();
        let err = self.err.lock().unwrap().clone();
        (v, err)
    }
}

/// A test that fails before stop still ends its eval (best-effort: it is not joined).
impl Drop for Live {
    fn drop(&mut self) {
        if self.done.is_some() {
            self.quit();
        }
    }
}

/// One response off `s`: its head (without the empty line) and its body (by Content-Length,
/// else until EOF). None at EOF before a response.
fn read_response(s: &mut TcpStream) -> Option<(String, Vec<u8>)> {
    let mut head = Vec::new();
    let mut b = [0u8; 1];
    while !head.ends_with(b"\r\n\r\n") {
        match s.read(&mut b) {
            Ok(1) => head.push(b[0]),
            _ => return None,
        }
    }
    let head = String::from_utf8(head[..head.len() - 4].to_vec()).unwrap();
    let n = head.lines().find_map(|l| {
        let (k, v) = l.split_once(':')?;
        k.eq_ignore_ascii_case("content-length")
            .then(|| v.trim().parse::<usize>().unwrap())
    });
    let body = match n {
        Some(n) => {
            let mut body = vec![0; n];
            s.read_exact(&mut body).ok()?;
            body
        }
        None => {
            let mut body = Vec::new();
            s.read_to_end(&mut body).ok()?;
            body
        }
    };
    Some((head, body))
}

/// Whether the peer has closed `s` (a read gives EOF or a reset, not data or a timeout).
fn at_eof(s: &mut TcpStream) -> bool {
    let mut b = [0u8; 1];
    match s.read(&mut b) {
        Ok(0) => true,
        Err(e) if e.kind() == std::io::ErrorKind::ConnectionReset => true,
        _ => false,
    }
}

/// Sends `req` on a new connection and reads one response and the close after it.
fn refused(live: &Live, req: &[u8]) -> String {
    let mut s = live.connect();
    s.write_all(req).unwrap();
    let (head, _) = read_response(&mut s).unwrap_or_else(|| panic!("no response to {req:?}"));
    assert!(head.contains("\r\nConnection: close"), "{head}");
    assert!(at_eof(&mut s), "still open after {req:?}");
    head.lines().next().unwrap().to_string()
}

#[test]
fn pipelined_requests_get_responses_in_order() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        let mut s = live.connect();
        s.write_all(
            b"GET /say/a HTTP/1.1\r\nHost: h\r\n\r\nPOST /echo/b HTTP/1.1\r\nHost: h\r\nContent-Length: 2\r\n\r\nxyGET /say/c HTTP/1.1\r\nHost: h\r\n\r\n",
        )
        .unwrap();
        let bodies: Vec<Vec<u8>> = (0..3).map(|_| read_response(&mut s).unwrap().1).collect();
        assert_eq!(bodies, [&b"a"[..], b"b:xy", b"c"], "seed {seed}");
        live.stop();
    }
}

#[test]
fn expect_100_continue_gets_an_interim_response() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        let mut s = live.connect();
        s.write_all(b"POST /echo/1 HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n")
            .unwrap();
        // Without the interim response, the 25 bytes read are the 408 at the request-timeout.
        let mut interim = [0u8; 25];
        s.read_exact(&mut interim).unwrap();
        assert_eq!(&interim, b"HTTP/1.1 100 Continue\r\n\r\n", "seed {seed}");
        s.write_all(b"hello").unwrap();
        let (head, body) = read_response(&mut s).unwrap();
        assert!(head.starts_with("HTTP/1.1 200 OK\r\n"), "{head}");
        assert_eq!(body, b"1:hello");
        live.stop();
    }
}

#[test]
fn an_oversized_head_is_431_and_closes() {
    for seed in SEEDS {
        let live = start("(server-opts 1024 1048576 5000 5000 8)", seed);
        let req = format!(
            "GET /hit/x HTTP/1.1\r\nHost: h\r\nX: {}\r\n\r\n",
            "a".repeat(2000)
        );
        assert_eq!(
            refused(&live, req.as_bytes()),
            "HTTP/1.1 431 Request Header Fields Too Large"
        );
        // A head just under the limit is served.
        let mut s = live.connect();
        let ok = format!(
            "GET /say/ok HTTP/1.1\r\nHost: h\r\nX: {}\r\n\r\n",
            "a".repeat(900)
        );
        s.write_all(ok.as_bytes()).unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"ok");
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

#[test]
fn an_oversized_body_is_413_and_closes() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 100 5000 5000 8)", seed);
        assert_eq!(
            refused(
                &live,
                b"POST /hit/x HTTP/1.1\r\nHost: h\r\nContent-Length: 1000\r\n\r\n"
            ),
            "HTTP/1.1 413 Content Too Large"
        );
        let chunked = format!(
            "POST /hit/x HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\nc8\r\n{}\r\n0\r\n\r\n",
            "a".repeat(200)
        );
        assert_eq!(
            refused(&live, chunked.as_bytes()),
            "HTTP/1.1 413 Content Too Large"
        );
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

/// A request-timeout of 200 ms answers a head that stops arriving with a 408; the bound, far
/// over 200 ms and far under the idle-timeout of 120 s, says it is the request-timeout's.
#[test]
fn a_slow_request_is_408() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 200 120000 8)", seed);
        let mut s = live.connect();
        let t0 = Instant::now();
        s.write_all(b"GET /say/a HTTP/1.1\r\nHo").unwrap();
        let (head, _) = read_response(&mut s).unwrap();
        assert!(
            head.starts_with("HTTP/1.1 408 Request Timeout\r\n"),
            "{head}"
        );
        assert!(at_eof(&mut s));
        assert!(
            t0.elapsed() < Duration::from_secs(30),
            "seed {seed}: {:?}",
            t0.elapsed()
        );
        live.stop();
    }
}

/// A handler that outlasts the request-timeout (200 ms) by far (60 s) is answered with a 408.
#[test]
fn a_slow_handler_is_408() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 200 120000 8)", seed);
        let mut s = live.connect();
        s.write_all(b"GET /sleep/60000 HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        let (head, body) = read_response(&mut s).unwrap();
        assert!(
            head.starts_with("HTTP/1.1 408 Request Timeout\r\n"),
            "{head}"
        );
        assert_eq!(body, b"request timeout");
        assert!(at_eof(&mut s), "seed {seed}");
        live.stop();
    }
}

/// An idle-timeout of 100 ms closes a connection that sends nothing, and one kept alive after
/// a request; the bounds, far over 100 ms and far under the request-timeout of 120 s, say it is
/// the idle-timeout's close.
#[test]
fn idle_connections_close_after_idle_timeout() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 120000 100 8)", seed);
        let mut s = live.connect();
        let t0 = Instant::now();
        assert!(at_eof(&mut s), "seed {seed}");
        assert!(t0.elapsed() < Duration::from_secs(30), "{:?}", t0.elapsed());
        // After a request too.
        let mut s = live.connect();
        s.write_all(b"GET /say/a HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"a");
        let t0 = Instant::now();
        assert!(at_eof(&mut s));
        assert!(t0.elapsed() < Duration::from_secs(30), "{:?}", t0.elapsed());
        live.stop();
    }
}

#[test]
fn malformed_requests_are_400_and_run_no_handler() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        for req in [
            &b"GET /hit/a b HTTP/1.1\r\nHost: h\r\n\r\n"[..],
            b"GET /hit/x HTTP/1.1\r\nHost: h\r\nBad Header: x\r\n\r\n",
            b"GET /hit/x HTTP/1.1\r\nHost: h\r\nX: a\r\n b\r\n\r\n",
            b"POST /hit/x HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
            b"POST /hit/x HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab",
            b"GET /hit/x HTTP/1.1\r\n\r\n",
        ] {
            assert_eq!(refused(&live, req), "HTTP/1.1 400 Bad Request", "{req:?}");
        }
        let mut s = live.connect();
        s.write_all(b"GET /count HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"0", "seed {seed}");
        assert_eq!(live.stop().0, "0");
    }
}

#[test]
fn unknown_transfer_coding_is_501() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            refused(
                &live,
                b"POST /hit/x HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: gzip\r\n\r\n"
            ),
            "HTTP/1.1 501 Not Implemented"
        );
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

#[test]
fn http_2_is_505() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            refused(&live, b"GET /hit/x HTTP/2.0\r\nHost: h\r\n\r\n"),
            "HTTP/1.1 505 HTTP Version Not Supported"
        );
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

#[test]
fn http_1_0_without_keep_alive_closes() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        let mut s = live.connect();
        s.write_all(b"GET /say/a HTTP/1.0\r\n\r\nGET /hit/x HTTP/1.0\r\n\r\n")
            .unwrap();
        let (head, body) = read_response(&mut s).unwrap();
        assert!(head.starts_with("HTTP/1.1 200 OK\r\n"), "{head}");
        assert!(head.contains("\r\nConnection: close"), "{head}");
        assert_eq!(body, b"a");
        assert!(at_eof(&mut s));
        // With keep-alive it stays open.
        let mut s = live.connect();
        s.write_all(b"GET /say/b HTTP/1.0\r\nConnection: keep-alive\r\n\r\n")
            .unwrap();
        let (head, body) = read_response(&mut s).unwrap();
        assert!(head.contains("\r\nConnection: keep-alive"), "{head}");
        assert_eq!(body, b"b");
        s.write_all(b"GET /say/c HTTP/1.0\r\n\r\n").unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"c");
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

#[test]
fn max_connections_makes_accept_wait() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 120000 120000 2)", seed);
        // Two connections served and kept open take both slots.
        let mut held: Vec<TcpStream> = (0..2)
            .map(|_| {
                let mut s = live.connect();
                s.write_all(b"GET /say/x HTTP/1.1\r\nHost: h\r\n\r\n")
                    .unwrap();
                assert_eq!(read_response(&mut s).unwrap().1, b"x");
                s
            })
            .collect();
        // A third connects (the backlog) but is not served while they are open.
        let mut third = live.connect();
        third
            .write_all(b"GET /say/third HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        third
            .set_read_timeout(Some(Duration::from_millis(300)))
            .unwrap();
        let mut b = [0u8; 1];
        assert!(third.read(&mut b).is_err(), "seed {seed}: served too early");
        // One closes: its slot frees, and the third is answered.
        drop(held.remove(0));
        third.set_read_timeout(Some(WAIT)).unwrap();
        assert_eq!(read_response(&mut third).unwrap().1, b"third");
        drop(held);
        drop(third);
        live.stop();
    }
}

#[test]
fn a_client_reset_mid_response_doesnt_stop_the_server() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        {
            let mut s = live.connect();
            s.write_all(b"GET /big HTTP/1.1\r\nHost: h\r\n\r\n")
                .unwrap();
            let mut b = [0u8; 100];
            s.read_exact(&mut b).unwrap();
            // Dropped without reading the rest of the 1 MiB.
        }
        let mut s = live.connect();
        s.write_all(b"GET /say/ok HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"ok", "seed {seed}");
        live.stop();
    }
}

/// server-run ends with (Ok unit) once its listener is closed (no connection open), and closes
/// the server's done Chan as it ends (plan A14): a server-stop after it finds done closed and
/// gives true at once, though its grace is long.
#[test]
fn server_run_ends_when_the_listener_closes_and_closes_done() {
    let c = image();
    for seed in SEEDS {
        let src = format!(
            "(use std.http) (use std.net)
             (scope (fn (s) (match (tcp-listen \"127.0.0.1\" 0)
               ((Err e) (panic \"listen\"))
               ((Ok l) (let ((n (mutex 0)) (entered (chan 64)))
                 (let ((srv (http-serve server-defaults {APP} l)))
                   (let ((t (spawn (fn () (server-run srv)) s)))
                     (let ((u (sleep 50)))
                       (let ((v (listener-close l)))
                         (let ((r (await t)))
                           (let ((t0 (now-ms unit)))
                             (let ((ok (server-stop 120000 srv)))
                               (Pair r (Pair ok (< (- (now-ms unit) t0) 30000)))))))))))))))"
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair (Ok unit) (Pair true true))",
            "seed {seed}"
        );
    }
}

// ---------------------------------------------------------------- server-stop (Task 11)

/// An eval that serves APP under `opts` on 127.0.0.1:0 (server-run spawned as `t` in scope `s`),
/// binds `srv`, `base` ("http://127.0.0.1:PORT"), `port`, the start time `t0` and `n`, and gives
/// `body`'s value; `body` stops the server itself.
fn stop_session(opts: &str, body: &str) -> String {
    format!(
        "(use std.http) (use std.net)
         (scope (fn (s) (match (tcp-listen \"127.0.0.1\" 0)
           ((Err e) (panic \"listen\"))
           ((Ok l) (let ((n (mutex 0)) (entered (chan 64)))
             (let ((srv (http-serve {opts} {APP} l)))
               (let ((t (spawn (fn () (server-run srv)) s)))
                 (let ((port (match (server-addr srv) ((Pair _ p) p))))
                   (let ((base (string-append \"http://127.0.0.1:\" (from-int port))))
                     {body})))))))))"
    )
}

/// A GET of `path` from a client of its own, on a task of its own in scope `s`: its
/// (status, body, whether its Connection header is close), or the error.
fn get_task(path: &str) -> String {
    format!(
        "(spawn (fn () (match (get (string-append base \"{path}\") (client-new unit))
           ((Ok (HttpResponse st _ hs b)) (Right (Pair st (Pair (unwrap-or \"?\" (bytes->string b))
             (any (fn (h) (match h ((Pair k v) (if (eq k \"Connection\") (eq v \"close\") false)))) hs)))))
           ((Err e) (Left (show e))))) s)"
    )
}

/// A 200 ms handler that has started (it signals `entered`) before the stop is answered (whole,
/// with Connection: close, as the server is stopping): the stop gives true within its grace (30 s,
/// long so a loaded machine cannot outlast it), and server-run gives (Ok unit).
#[test]
fn server_stop_drains_in_flight_requests() {
    let c = image();
    for seed in SEEDS {
        let src = stop_session(
            "server-defaults",
            &format!(
                "(let ((c {}))
                   (let ((u (recv entered)))
                     (let ((t0 (now-ms unit)))
                       (let ((ok (server-stop 30000 srv)))
                         (let ((took (- (now-ms unit) t0)))
                           (Pair ok (Pair (< took 30000) (Pair (await t) (await c)))))))))",
                get_task("/hold/200")
            ),
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair true (Pair true (Pair (Ok unit) (Right (Pair 200 (Pair \"held\" true))))))",
            "seed {seed}"
        );
    }
}

/// A 120 s handler under a 300 ms grace: the stop cancels it and gives false well before the
/// handler would end (within 30 s); its client reads EOF (an error, not a response), and
/// server-run gives (Ok unit).
#[test]
fn server_stop_cancels_after_grace() {
    let c = image();
    for seed in SEEDS {
        let src = stop_session(
            "server-defaults",
            &format!(
                "(let ((c {}))
                   (let ((u (recv entered)))
                     (let ((t0 (now-ms unit)))
                       (let ((ok (server-stop 300 srv)))
                         (let ((took (- (now-ms unit) t0)))
                           (Pair ok (Pair (< took 30000) (Pair (await t) (match (await c) ((Left _) \"eof\") ((Right r) (show r)))))))))))",
                get_task("/hold/120000")
            ),
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair false (Pair true (Pair (Ok unit) \"eof\")))",
            "seed {seed}"
        );
    }
}

/// Idle connections close at once at a stop, under an idle-timeout of 120 s: one kept alive
/// after a request (the client's pool holds it) and one that never sent a byte, which reads EOF.
/// The stop gives true well within its grace (120 s; at once is under 30 s).
#[test]
fn server_stop_closes_idle_keep_alive_connections_at_once() {
    let c = image();
    for seed in SEEDS {
        let src = stop_session(
            "(server-opts 16384 1048576 120000 120000 8)",
            "(let ((cl (client-new unit)))
               (let ((r (match (get (string-append base \"/say/a\") cl) ((Ok (HttpResponse st _ _ b)) (Pair st b)) ((Err e) (panic (show e))))))
                 (match (tcp-connect \"127.0.0.1\" port)
                   ((Err e) (panic \"connect\"))
                   ((Ok raw) (let ((u (sleep 50))) ; lets the server park raw as idle; if the stop comes first, raw reads EOF all the same
                     (let ((t0 (now-ms unit)))
                       (let ((ok (server-stop 120000 srv)))
                         (let ((took (- (now-ms unit) t0)))
                           (let ((eof (match (timeout 30000 (fn () (tcp-read 10 raw))) ((Some (Ok b)) (eq (bytes-length b) 0)) ((Some (Err _)) true) ((None) false))))
                             (let ((v (tcp-close raw)))
                               (Pair r (Pair ok (Pair (< took 30000) (Pair eof (await t)))))))))))))))",
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair (Pair 200 #x\"61\") (Pair true (Pair true (Pair true (Ok unit)))))",
            "seed {seed}"
        );
    }
}

/// A request in flight at the stop (its head is in, its handler running) is answered with
/// Connection: close, though it asked for nothing.
#[test]
fn a_request_in_flight_at_stop_gets_connection_close() {
    let c = image();
    for seed in SEEDS {
        let src = stop_session(
            "server-defaults",
            "(match (tcp-connect \"127.0.0.1\" port)
               ((Err e) (panic \"connect\"))
               ((Ok raw) (let ((w (tcp-write (string->bytes \"GET /hold/200 HTTP/1.1\\r\\nHost: h\\r\\n\\r\\n\") raw)))
                 (let ((u (recv entered)))
                   (let ((ok (server-stop 30000 srv)))
                     (let ((got (fold (fn (acc i) (match acc ((Pair buf more) (if more (match (tcp-read 65536 raw)
                                  ((Ok b) (if (eq (bytes-length b) 0) (Pair buf false) (Pair (bytes-append buf b) true)))
                                  ((Err _) (Pair buf false))) acc)))) (Pair #x\"\" true) (range 0 50))))
                         (let ((v (tcp-close raw)))
                           (Pair ok (Pair (unwrap-or \"?\" (bytes->string (match got ((Pair buf _) buf)))) (await t))))))))))",
        );
        assert_eq!(
            run(&c, &src, seed).0,
            "(Pair true (Pair \"HTTP/1.1 200 OK\\r\\nContent-Type: text/plain; charset=utf-8\\r\\nContent-Length: 4\\r\\nConnection: close\\r\\n\\r\\nheld\" (Ok unit)))",
            "seed {seed}"
        );
    }
}

/// A stop before server-run closes the listener and marks the server stopping (true: nothing
/// to wait for); server-run then gives (Ok unit) at once, and a stop after that gives true at
/// once. A running server stopped twice: true both times, the second at once.
#[test]
fn server_stop_before_run_and_twice_is_harmless() {
    let c = image();
    for seed in SEEDS {
        let src = "(use std.http) (use std.net)
         (let ((mk (fn () (match (tcp-listen \"127.0.0.1\" 0) ((Err e) (panic \"listen\")) ((Ok l) (http-serve server-defaults (fn (req) (text 200 \"x\")) l))))))
           (let ((a (mk unit)))
             (let ((t0 (now-ms unit)))
               (let ((s1 (server-stop 120000 a)))
                 (let ((r (server-run a)))
                   (let ((s2 (server-stop 120000 a)))
                     (let ((quick (< (- (now-ms unit) t0) 30000)))
                       (let ((b (mk unit)))
                         (scope (fn (s) (let ((t (spawn (fn () (server-run b)) s)))
                           (let ((u (sleep 50))) ; lets server-run start; a stop before it gives true all the same
                             (let ((t1 (now-ms unit)))
                               (let ((s3 (server-stop 120000 b)))
                                 (let ((s4 (server-stop 120000 b)))
                                   (Pair (Pair s1 (Pair r (Pair s2 quick)))
                                         (Pair s3 (Pair s4 (Pair (< (- (now-ms unit) t1) 30000) (await t))))))))))))))))))))";
        assert_eq!(
            run(&c, src, seed).0,
            "(Pair (Pair true (Pair (Ok unit) (Pair true true))) (Pair true (Pair true (Pair true (Ok unit)))))",
            "seed {seed}"
        );
    }
}

/// The server's internals are not the user's (L1): HttpServer cannot be taken apart outside
/// std.http.
#[test]
fn server_is_opaque() {
    let c = image();
    let src = "(use std.http) (use std.net)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) 0)
        ((Ok l) (match (http-serve server-defaults (fn (req) (text 200 \"x\")) l) ((HttpServer _ _ _ _ _ _) 1))))";
    let ds = match eval(&c, src, &server_cfg(0)) {
        Err(ds) => ds,
        Ok(e) => panic!("took a Server apart: {:?}", e.outcome),
    };
    assert!(
        format!("{ds:?}").contains("opaque"),
        "not refused as opaque: {ds:#?}"
    );
}

// ---------------------------------------------------------------- streaming (Task 10)

/// The raw response /stream gives an HTTP/1.1 client: chunked, the empty piece skipped, 300 as
/// "12c", then the last chunk.
fn stream_response(conn: &str) -> String {
    format!(
        "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nTransfer-Encoding: chunked\r\n{conn}\r\n\
         2\r\nab\r\n12c\r\n{}\r\n0\r\n\r\n",
        "x".repeat(300)
    )
}

/// /say/z's response, closing.
const SAY_Z_CLOSE: &str = "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 1\r\nConnection: close\r\n\r\nz";

/// Sends `req` on a new connection and reads everything until the server closes it.
fn exchange(live: &Live, req: &[u8]) -> String {
    let mut s = live.connect();
    s.write_all(req).unwrap();
    let mut all = Vec::new();
    s.read_to_end(&mut all)
        .unwrap_or_else(|e| panic!("no close after {req:?}: {e}"));
    String::from_utf8(all).unwrap()
}

#[test]
fn a_chunked_response_streams_until_none() {
    let c = image();
    for seed in SEEDS {
        // The alang client reads the pieces joined.
        let src = with_client(
            "server-defaults",
            APP,
            &status_body("(get (string-append base \"/stream\") cl)"),
        );
        assert_eq!(
            run(&c, &src, seed).0,
            format!("(Right (Pair 200 \"ab{}\"))", "x".repeat(300)),
            "seed {seed}"
        );
        // A raw client sees the framing, and the connection stays open after the last chunk.
        let live = start("server-defaults", seed);
        assert_eq!(
            exchange(
                &live,
                b"GET /stream HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            format!("{}{SAY_Z_CLOSE}", stream_response("")),
            "seed {seed}"
        );
        live.stop();
    }
}

#[test]
fn a_fault_mid_stream_aborts_the_connection() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        // No last chunk: the piece before the fault, then EOF; the next request is not answered.
        assert_eq!(
            exchange(
                &live,
                b"GET /midfault HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\n\r\n"
            ),
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n",
            "seed {seed}"
        );
        let (_, err) = live.stop();
        assert_eq!(
            err.matches("abort GET /midfault: eval.panic: mid").count(),
            1,
            "seed {seed}: {err}"
        );
    }
}

#[test]
fn a_streamed_response_to_http_1_0_is_close_delimited() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        let want = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nConnection: close\r\n\r\nab{}",
            "x".repeat(300)
        );
        assert_eq!(
            exchange(&live, b"GET /stream HTTP/1.0\r\n\r\n"),
            want,
            "seed {seed}"
        );
        // Even when it asked for keep-alive: the body ends at the close.
        assert_eq!(
            exchange(
                &live,
                b"GET /stream HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /say/z HTTP/1.0\r\n\r\n"
            ),
            want,
            "seed {seed}"
        );
        live.stop();
    }
}

#[test]
fn head_on_a_stream_sends_no_body_and_calls_no_producer() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        // GET's framing header, no body; the connection stays open for the next request.
        assert_eq!(
            exchange(
                &live,
                b"HEAD /never HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            format!(
                "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nTransfer-Encoding: chunked\r\n\r\n{SAY_Z_CLOSE}"
            ),
            "seed {seed}"
        );
        let (_, err) = live.stop();
        assert!(!err.contains("called"), "seed {seed}: {err}");
    }
}

/// The producer is called on the connection's own task, outside request-timeout's `within`
/// (plan A17): one holding a Ref streams under server-defaults (request-timeout on) with no
/// task.not_sendable.
#[test]
fn a_producer_can_hold_a_ref() {
    let c = image();
    for seed in SEEDS {
        let app = "(fn (req) (let ((k (ref 0)))
          (stream 200 \"text/plain\" (fn () (let ((i (ref-get k)))
            (if (< i 3) (let ((u (ref-set! (+ i 1) k))) (Some (string->bytes (from-int i)))) (None)))))))";
        let src = with_client(
            "server-defaults",
            app,
            &status_body("(get (string-append base \"/\") cl)"),
        );
        let (v, err) = run(&c, &src, seed);
        assert_eq!(v, "(Right (Pair 200 \"012\"))", "seed {seed}: {err}");
        assert!(!err.contains("not_sendable"), "seed {seed}: {err}");
    }
}

/// A lingering close (deferred review item I-4): a request refused before its body is read (a
/// Content-Length of 10 MB over max-body), whose client has sent part of that body before
/// reading, gets its 413 whole, then a clean EOF. A plain close with the body unread would
/// reset the connection, and the reset can destroy the 413 before the client reads it.
#[test]
fn a_refused_body_is_drained_so_the_413_arrives_whole() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 5000 5000 8)", seed);
        for _ in 0..3 {
            let mut s = live.connect();
            let mut req =
                b"POST /hit/x HTTP/1.1\r\nHost: h\r\nContent-Length: 10485760\r\n\r\n".to_vec();
            req.extend(std::iter::repeat_n(b'a', 96 * 1024));
            s.write_all(&req)
                .unwrap_or_else(|e| panic!("seed {seed}: the body's write failed: {e}"));
            let (head, body) = read_response(&mut s).expect("the 413, whole");
            assert!(
                head.starts_with("HTTP/1.1 413 Content Too Large\r\n"),
                "{head}"
            );
            assert!(head.contains("\r\nConnection: close"), "{head}");
            assert_eq!(body, b"body too large");
            let mut b = [0u8; 1];
            match s.read(&mut b) {
                Ok(0) => {}
                r => panic!("seed {seed}: not a clean EOF after the 413: {r:?}"),
            }
        }
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

/// The lingering close's drain is bounded (internal.linger-ms, internal.linger-bytes): a client
/// that sends 1 MiB of a refused body and reads nothing sees the connection closed (EOF or a
/// reset) soon (the drain gives up after 500 ms or 256 KiB; the bound, 30 s, is far under the
/// server's timeouts of 120 s, which would end an unbounded drain), and the slot frees: the
/// next request on a server with one connection is answered.
#[test]
fn a_lingering_close_drains_within_its_bounds() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 100 120000 120000 1)", seed);
        let mut s = live.connect();
        s.write_all(b"POST /hit/x HTTP/1.1\r\nHost: h\r\nContent-Length: 10485760\r\n\r\n")
            .unwrap();
        let t0 = Instant::now();
        let mut w = s.try_clone().unwrap();
        w.set_write_timeout(Some(WAIT)).unwrap();
        let writer = std::thread::spawn(move || {
            let _ = w.write_all(&vec![b'a'; 1 << 20]);
        });
        // Nothing read until the writer is done (or has failed on the close).
        writer.join().unwrap();
        let mut sink = Vec::new();
        let closed = match s.read_to_end(&mut sink) {
            Ok(_) => true,
            Err(e) => e.kind() == std::io::ErrorKind::ConnectionReset,
        };
        assert!(closed, "seed {seed}: not closed after {:?}", t0.elapsed());
        assert!(
            t0.elapsed() < Duration::from_secs(30),
            "seed {seed}: closed after {:?}",
            t0.elapsed()
        );
        drop(s);
        let mut s = live.connect();
        s.write_all(b"GET /say/ok HTTP/1.1\r\nHost: h\r\n\r\n")
            .unwrap();
        assert_eq!(read_response(&mut s).unwrap().1, b"ok", "seed {seed}");
        drop(s);
        assert_eq!(live.stop().0, "0", "seed {seed}");
    }
}

// ---------------------------------------------------------------- Respond (N7b)

#[test]
fn a_respond_stream_is_byte_identical_to_a_plain_one() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            exchange(
                &live,
                b"GET /r/stream HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            format!("{}{SAY_Z_CLOSE}", stream_response("")),
            "seed {seed}"
        );
        live.stop();
    }
}

#[test]
fn a_late_set_header_aborts_the_respond_stream() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            exchange(
                &live,
                b"GET /r/late HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\n\r\n"
            ),
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n",
            "seed {seed}"
        );
        let (_, err) = live.stop();
        assert_eq!(
            err.matches("abort GET /r/late: eval.panic: set-header: after the first write")
                .count(),
            1,
            "seed {seed}: {err}"
        );
    }
}

#[test]
fn head_on_a_respond_stream_runs_the_body_to_its_first_write_only() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            exchange(
                &live,
                b"HEAD /r/never HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            format!(
                "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nTransfer-Encoding: chunked\r\n\r\n{SAY_Z_CLOSE}"
            ),
            "seed {seed}"
        );
        let (_, err) = live.stop();
        assert!(!err.contains("called"), "seed {seed}: {err}");
    }
}

/// request-timeout covers a Respond body up to its first write only (plan B8): /r/slow sleeps
/// 1000 ms after it under a 200 ms request-timeout and still sends both pieces.
#[test]
fn a_respond_stream_outlives_request_timeout() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 200 5000 16)", seed);
        assert_eq!(
            exchange(
                &live,
                b"GET /r/slow HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n1\r\na\r\n1\r\nb\r\n0\r\n\r\n",
            "seed {seed}"
        );
        live.stop();
    }
}

/// A client that drops an endless Respond stream: the server drops the suspended body and serves
/// the next connection. The server takes one connection at a time, so the next one is served
/// only once the dropped stream's connection is released.
#[test]
fn a_client_dropping_a_respond_stream_doesnt_stop_the_server() {
    for seed in SEEDS {
        let live = start("(server-opts 16384 1048576 120000 120000 1)", seed);
        {
            let mut s = live.connect();
            s.write_all(b"GET /r/forever HTTP/1.1\r\nHost: h\r\n\r\n")
                .unwrap();
            let mut buf = [0u8; 64];
            let n = s.read(&mut buf).unwrap();
            assert!(n > 0, "seed {seed}");
        }
        assert_eq!(
            exchange(
                &live,
                b"GET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            SAY_Z_CLOSE,
            "seed {seed}"
        );
        live.stop();
    }
}

/// 20,000 writes, each resuming the body once, complete within server_cfg's max_steps (about
/// 1,050 steps a write). One seed only, for cost.
#[test]
fn a_long_respond_stream_completes() {
    let live = start("server-defaults", 0);
    let got = exchange(
        &live,
        b"GET /r/many HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n",
    );
    let want = format!(
        "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n{}0\r\n\r\n",
        "1\r\na\r\n".repeat(20000)
    );
    assert!(
        got == want,
        "got {} bytes, want {}; its tail: {:?}",
        got.len(),
        want.len(),
        &got[got.len().saturating_sub(200)..]
    );
    live.stop();
}

#[test]
fn a_respond_stream_to_http_1_0_is_close_delimited() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        let want = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nConnection: close\r\n\r\nab{}",
            "x".repeat(300)
        );
        assert_eq!(
            exchange(&live, b"GET /r/stream HTTP/1.0\r\n\r\n"),
            want,
            "seed {seed}"
        );
        assert_eq!(
            exchange(
                &live,
                b"GET /r/stream HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /say/z HTTP/1.0\r\n\r\n"
            ),
            want,
            "seed {seed}"
        );
        live.stop();
    }
}

/// A Respond body that never writes (plan B7): its head with an empty body, Content-Length: 0,
/// and the connection stays open for the next request.
#[test]
fn a_respond_body_that_never_writes_is_content_length_0() {
    for seed in SEEDS {
        let live = start("server-defaults", seed);
        assert_eq!(
            exchange(
                &live,
                b"GET /r/empty HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
            ),
            format!("HTTP/1.1 201 Created\r\nX-E: 1\r\nContent-Length: 0\r\n\r\n{SAY_Z_CLOSE}"),
            "seed {seed}"
        );
        live.stop();
    }
}

// ---------------------------------------------------------------- the native differential

/// The server session the native differential runs (`t.main`): a server and the alang client
/// in one scope. Two keep-alive requests on one client, three pipelined ones over a raw
/// connection (tcp-write; the last asks to close), a chunked stream, a 404, a 405 and a 500
/// (logged to stderr), an effect-style (http-handler) response by GET and by a raw HEAD (whose
/// body is dropped at its first write), then a stop with one request in flight (a /hold handler that has
/// signalled it started); then a second server whose 60 s /hold handler outlasts a 100 ms grace,
/// so its stop cancels it and gives false. The transcript is printed once everything has been
/// joined.
const SESSION: &str = r#"(namespace t)
(use std.http)
(use std.net)
(use std.list)
(def app (fn (entered) (router-handler (routes
  (Cons (route-get "/say/:w" (fn (req) (text 200 (unwrap-or "" (req-param "w" req)))))
  (Cons (route-get "/hold/:ms" (fn (req) (let ((u (send unit entered))) (let ((v (sleep (unwrap-or 0 (to-int (unwrap-or "0" (req-param "ms" req))))))) (text 200 "held")))))
  (Cons (route-get "/boom" (fn (req) (let ((u (panic "boom"))) (text 200 "unreachable"))))
  (Cons (route-get "/stream" (fn (req) (let ((left (ref (Cons #x"6162" (Cons #x"" (Cons (string->bytes "cde") (Nil)))))))
    (stream 200 "text/plain" (fn () (match (ref-get left) ((Nil) (None)) ((Cons p more) (let ((u (ref-set! more left))) (Some p)))))))))
  (Cons (route-get "/r" (http-handler (fn (req) (let ((u (set-status 201)) (u (set-header "X-R" "1")) (u (write-text "r1"))) (write-text "r2")))))
  (Nil))))))))))
(def shown (fn (r) (match r
  ((Ok (HttpResponse st _ _ b)) (string-append (from-int st) (string-append " " (unwrap-or "?" (bytes->string b)))))
  ((Err e) (string-append "error " (show e))))))
(def read-all (fn (c acc) (match (tcp-read 65536 c)
  ((Ok b) (if (eq (bytes-length b) 0) acc (read-all c (bytes-append acc b))))
  ((Err _) acc))))
(def say (fn (xs) (match xs ((Nil) unit) ((Cons x r) (let ((u (println x))) (say r))))))
(def first (fn (s) (match (tcp-listen "127.0.0.1" 0)
  ((Err e) (Cons "listen failed" (Nil)))
  ((Ok l) (let ((entered (chan 4)))
    (let ((srv (http-serve (server-opts 16384 1048576 30000 5000 16) (app entered) l)))
    (let ((t (spawn (fn () (server-run srv)) s)))
      (let ((port (match (server-addr srv) ((Pair _ p) p))))
        (let ((base (string-append "http://127.0.0.1:" (from-int port))) (cl (client-new unit)))
          (let ((r1 (shown (get (string-append base "/say/a") cl))))
          (let ((r2 (shown (get (string-append base "/say/b") cl))))
          (let ((r3 (match (tcp-connect "127.0.0.1" port)
                      ((Err e) "connect failed")
                      ((Ok c) (let ((w (tcp-write (string->bytes "GET /say/x HTTP/1.1\r\nHost: h\r\n\r\nGET /say/y HTTP/1.1\r\nHost: h\r\n\r\nGET /say/z HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n") c)))
                        (let ((all (read-all c #x"")))
                          (let ((v (tcp-close c))) (show (unwrap-or "?" (bytes->string all))))))))))
          (let ((r4 (shown (get (string-append base "/stream") cl))))
          (let ((r5 (shown (get (string-append base "/nope") cl))))
          (let ((r6 (shown (post (string-append base "/say/a") "text/plain" #x"" cl))))
          (let ((r7 (shown (get (string-append base "/boom") cl))))
          (let ((r10 (shown (get (string-append base "/r") cl))))
          (let ((r11 (match (tcp-connect "127.0.0.1" port)
                       ((Err e) "connect failed")
                       ((Ok c) (let ((w (tcp-write (string->bytes "HEAD /r HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n") c)))
                         (let ((all (read-all c #x"")))
                           (let ((v (tcp-close c))) (show (unwrap-or "?" (bytes->string all))))))))))
          (let ((late (spawn (fn () (shown (get (string-append base "/hold/200") (client-new unit)))) s)))
            (let ((u (recv entered)))
              (let ((stopped (server-stop 30000 srv)))
                (let ((r8 (await late)))
                  (let ((r9 (await t)))
                    (Cons r1 (Cons r2 (Cons r3 (Cons r4 (Cons r5 (Cons r6 (Cons r7 (Cons r10 (Cons r11 (Cons r8
                      (Cons (string-append "stop " (show stopped)) (Cons (string-append "run " (show r9)) (Nil))))))))))))))))))))))))))))))))))))
(def second (fn (s) (match (tcp-listen "127.0.0.1" 0)
  ((Err e) (Cons "listen failed" (Nil)))
  ((Ok l) (let ((entered (chan 4)))
    (let ((srv (http-serve server-defaults (app entered) l)))
    (let ((t (spawn (fn () (server-run srv)) s)))
      (let ((port (match (server-addr srv) ((Pair _ p) p))))
        (let ((late (spawn (fn () (match (get (string-append "http://127.0.0.1:" (string-append (from-int port) "/hold/60000")) (client-new unit))
                                    ((Ok _) "answered") ((Err _) "cut off"))) s)))
          (let ((u (recv entered)))
            (let ((stopped (server-stop 100 srv)))
              (let ((r1 (await late)))
                (let ((r2 (await t)))
                  (Cons (string-append "late " r1) (Cons (string-append "stop " (show stopped)) (Cons (string-append "run " (show r2)) (Nil)))))))))))))))))
(def main (fn () (scope (fn (s) (say (append (first s) (second s)))))))
"#;

/// The server session gives the same transcript natively, under one worker and under eight,
/// with the leak check on, as in the interpreter (plan Task 11 Step 3, spec §7): both log the
/// /boom fault, and nothing else, to stderr. Its second server, stopped past its grace, stands in
/// for the plan's stopping_leaks_nothing_natively: a stop that cancels connection tasks leaks
/// nothing natively either. Skipped, with a warning, without clang.
#[test]
fn native_and_interpreter_agree_on_a_server_session() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping the native server session");
        return;
    }
    let mut c = image();
    c.define(SESSION).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let cfg = Config {
        check_leaks: true,
        ..server_cfg(0)
    };
    let interp = eval(&c, "(t.main unit)", &cfg).unwrap_or_else(|ds| panic!("{ds:#?}"));
    assert_eq!(
        interp.outcome,
        EvalOutcome::Value("unit".into()),
        "{}",
        interp.stderr
    );
    let want = format!(
        "200 a\n200 b\n{:?}\n200 abcde\n404 Not Found\n405 Method Not Allowed\n\
         500 Internal Server Error\n201 r1r2\n{:?}\n200 held\nstop true\nrun (Ok unit)\nlate cut off\nstop false\nrun (Ok unit)\n",
        "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 1\r\n\r\nx\
         HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 1\r\n\r\ny\
         HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 1\r\nConnection: close\r\n\r\nz",
        "HTTP/1.1 201 Created\r\nX-R: 1\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n"
    );
    assert_eq!(interp.stdout, want, "the interpreter's transcript");
    let dir = scratch("native");
    let prog = dir.path().join("prog");
    alang_llvm::build(&c, "t.main", &prog).unwrap_or_else(|ds| panic!("{ds:#?}"));
    for threads in [1, 8] {
        let o = run_native(&prog, threads);
        let out = String::from_utf8_lossy(&o.stdout);
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(o.status.code(), Some(0), "ALANG_THREADS={threads}: {err}");
        assert_eq!(out, interp.stdout, "ALANG_THREADS={threads}: {err}");
        assert_eq!(err, interp.stderr, "ALANG_THREADS={threads}");
    }
}

/// Runs `prog` with `ALANG_THREADS=threads` and the leak check, killing it after WAIT (so a
/// hang fails the test rather than the run).
fn run_native(prog: &Path, threads: usize) -> std::process::Output {
    use std::process::{Command, Stdio};
    let child = Command::new(prog)
        .env("ALANG_CHECK_LEAKS", "1")
        .env("ALANG_THREADS", threads.to_string())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let pid = child.id();
    let t0 = Instant::now();
    *WATCHED.lock().unwrap() = Some(pid);
    let watchdog = std::thread::spawn(move || {
        while t0.elapsed() < WAIT {
            std::thread::sleep(Duration::from_millis(50));
            if WATCHED.lock().unwrap().as_ref() != Some(&pid) {
                return;
            }
        }
        let _ = Command::new("kill").arg("-9").arg(pid.to_string()).status();
    });
    let o = child.wait_with_output().unwrap();
    *WATCHED.lock().unwrap() = None;
    let _ = watchdog.join();
    o
}

/// The native run the watchdog may kill.
static WATCHED: Mutex<Option<u32>> = Mutex::new(None);

/// server-stop called from one of the server's own handlers (the note says not to): its
/// request is in flight, so the stop waits out its grace, then cancels the accept task and with
/// it the handler's own connection: the handler never returns (its client reads EOF, no
/// response), and server-run gives (Ok unit).
#[test]
fn a_stop_from_the_servers_own_handler_cancels_that_handler() {
    let c = image();
    for seed in SEEDS {
        let src = "(use std.http) (use std.net)
         (scope (fn (s) (match (tcp-listen \"127.0.0.1\" 0)
           ((Err e) (panic \"listen\"))
           ((Ok l) (let ((box (mutex (None))) (back (chan 4)))
             (let ((srv (http-serve server-defaults
                          (fn (req) (match (with-mutex (fn (o) (Pair o o)) box)
                            ((Some me) (let ((r (server-stop 200 me))) (let ((u (send r back))) (text 200 \"returned\"))))
                            ((None) (text 500 \"no server\"))))
                          l)))
               (let ((u (with-mutex (fn (o) (Pair (Some srv) unit)) box)))
                 (let ((t (spawn (fn () (server-run srv)) s)))
                   (let ((port (match (server-addr srv) ((Pair _ p) p))))
                     (let ((r (match (get (string-append \"http://127.0.0.1:\" (from-int port)) (client-new unit))
                                ((Ok (HttpResponse st _ _ b)) (show st)) ((Err e) \"eof\"))))
                       (let ((run (await t)))
                         (Pair r (Pair run (match (timeout 100 (fn () (recv back))) ((Some _) \"stop returned\") ((None) \"stop never returned\")))))))))))))))";
        assert_eq!(
            run(&c, src, seed).0,
            "(Pair \"eof\" (Pair (Ok unit) \"stop never returned\"))",
            "seed {seed}"
        );
    }
}
