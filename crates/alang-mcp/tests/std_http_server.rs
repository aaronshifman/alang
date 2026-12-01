//! std.http's `files` handler (N7a plan Task 7, A22) on a real directory. `files` is an io
//! shell, so these tests pin it down: a router serving it is called directly through eval, with
//! no sockets, on a tree under the system temp dir (A36).

use std::path::{Path, PathBuf};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

fn image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

fn value(c: &Codebase, src: &str) -> String {
    let cfg = Config {
        timeout: Duration::from_secs(20),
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
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        let p = std::env::temp_dir().join(format!(
            "alang-std-http-server-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }

    fn write(&self, rel: &str, bytes: &[u8]) {
        let p = self.0.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, bytes).unwrap();
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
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
    let t = TempDir::new("serves");
    let root = t.0.join("public");
    t.write("public/app.css", b"body{}");
    t.write("public/img/Logo.PNG", &[0x89, 0x50, 0x00]);
    t.write("public/data.bin", b"\x01\x02");
    t.write("public/a b.txt", b"hi");
    t.write("public/.well-known/x", b"x");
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
        (
            "/static/.well-known/x",
            found("application/octet-stream", "78"),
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
    let t = TempDir::new("refuses");
    let root = t.0.join("public");
    t.write("secret.txt", b"secret");
    t.write("public/img/a.png", b"a");
    t.write("public/ok.txt", b"ok");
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
    let t = TempDir::new("forbidden");
    let root = t.0.join("public");
    t.write("public/locked.txt", b"x");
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
