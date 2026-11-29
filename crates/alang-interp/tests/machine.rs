#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_lower::lower;
use alang_store::Codebase;
use alang_syntax::parse_expr;
use alang_types::check_expr;

/// Runs `expr` against `defs`: its shown value (or `exit N`) or the fault, and the stdout.
fn run_with(defs: &str, expr: &str, cfg: &Config) -> (Result<String, Fault>, String) {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let h = cx.convert(&d).unwrap();
    let p = lower(&c, &h).unwrap();
    p.validate().unwrap();
    let mut io = CapturedIo::default();
    let mut budget = Budget::new(cfg);
    let (r, mut heap) = run(&p, &mut io, cfg, &mut budget);
    let r = r.and_then(|o| match o {
        Outcome::Value(w) => {
            let s = structural::show(&heap, &p, w, &mut budget)?;
            heap.dec(w)?;
            assert_eq!(heap.live(), 0, "{expr}: objects leaked");
            Ok(s)
        }
        Outcome::Exited(n) => Ok(format!("exit {n}")),
    });
    (r, io.stdout)
}

fn big() -> Config {
    Config {
        max_steps: 100_000_000,
        timeout: Duration::from_secs(60),
        no_reuse: true,
        ..Config::default()
    }
}

fn val(defs: &str, expr: &str) -> String {
    run_with(defs, expr, &big())
        .0
        .unwrap_or_else(|f| panic!("{expr}: {f:?}"))
}

fn fault(defs: &str, expr: &str) -> Fault {
    run_with(defs, expr, &big()).0.unwrap_err()
}

const ADD3: &str = "(def add3 (fn (a b c) (+ a (+ b c))))\n(def id (fn (x) x))";
const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
    (def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x t) (Cons (f x) (map f t))))))";

#[test]
fn arithmetic_wraps_at_63_bits() {
    assert_eq!(val("", "(+ 1 2)"), "3");
    assert_eq!(val("", "(* 4611686018427387903 2)"), "-2");
    assert_eq!(val("", "(/ -7 2)"), "-3");
    assert_eq!(val("", "(% -7 2)"), "-1");
    assert_eq!(val("", "(float->int -2.5)"), "-2");
}

#[test]
fn currying_in_every_shape() {
    assert_eq!(val(ADD3, "(add3 1 2 3)"), "6");
    assert_eq!(val(ADD3, "((add3 1) 2 3)"), "6");
    assert_eq!(val(ADD3, "(((add3 1) 2) 3)"), "6");
    assert_eq!(val(ADD3, "(let ((f (add3 1 2))) (f 4))"), "7");
    assert_eq!(val(ADD3, "(id add3 1 2 3)"), "6");
    assert_eq!(val("", "((fn (f) (f 1 2)) +)"), "3");
}

#[test]
fn closures_and_lets() {
    assert_eq!(val("", "(let ((k (fn (x) (fn (y) x)))) ((k 1) 2))"), "1");
    assert_eq!(val("", "(let ((x 1) (y (+ x 1))) (+ x y))"), "3");
    assert_eq!(val("", "(if (< 1 2) \"yes\" \"no\")"), "\"yes\"");
}

#[test]
fn matches_and_data() {
    assert_eq!(val(LIST, "(len (Cons 1 (Cons 2 (Nil))))"), "2");
    assert_eq!(
        val(LIST, "(map (fn (x) (* x 10)) (Cons 1 (Cons 2 (Nil))))"),
        "(Cons 10 (Cons 20 (Nil)))"
    );
    assert_eq!(val("", "(match \"bye\" (\"hi\" 1) (\"bye\" 2) (_ 0))"), "2");
    assert_eq!(val("", "(match #\\e (#\\a 1) (#\\e 2) (_ 0))"), "2");
    assert_eq!(val("", "(match (eq 2.5 0.0) (true 1) (false 2))"), "2");
}

#[test]
fn gadt_eval_runs() {
    let gadt = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
        (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
        (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))\n\
        (def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) \
        ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))))))";
    assert_eq!(
        val(
            gadt,
            "(eval (If (BoolE true) (Add (Lit 40) (Lit 2)) (Lit 0)))"
        ),
        "42"
    );
}

#[test]
fn cafs_are_computed_once() {
    let defs = "(def r (ref 0))\n(def bump (fn () (let ((u (ref-set! (+ (ref-get r) 1) r))) (ref-get r))))";
    assert_eq!(
        val(defs, "(let ((a (bump)) (b (bump))) (+ (* a 10) b))"),
        "12"
    );
}

#[test]
fn deep_recursion_uses_no_rust_stack() {
    let defs = "(def down (fn (n acc) (if (<= n 0) acc (down (- n 1) (+ acc 1)))))\n\
                (def sum (fn (n) (if (<= n 0) 0 (+ n (sum (- n 1))))))";
    assert_eq!(val(defs, "(down 1000000 0)"), "1000000");
    assert_eq!(val(defs, "(sum 100000)"), "5000050000");
}

#[test]
fn io_is_captured() {
    let (r, out) = run_with("", "(let ((u (print \"a\"))) (println \"b\"))", &big());
    assert_eq!((r.unwrap(), out.as_str()), ("unit".to_string(), "ab\n"));
    assert_eq!(val("", "(array-length (args unit))"), "0");
    assert_eq!(val("", "(exit 3)"), "exit 3");
}

#[test]
fn faults_name_their_definition() {
    let f = fault("(def boom (fn (x) (/ x 0)))", "(boom 1)");
    assert_eq!((f.code, f.fun.as_str()), ("eval.div_by_zero", "boom"));
    assert!(f.origin.is_some());
    assert_eq!(fault("", "(panic \"no\")").message, "no");
    assert_eq!(fault("", "(panic \"no\")").code, "eval.panic");
    assert_eq!(
        fault("", "(array-get 5 (array-new 1 0))").code,
        "eval.index_out_of_bounds"
    );
    assert_eq!(
        fault("", "(array-new -1 0)").code,
        "eval.index_out_of_bounds"
    );
    assert_eq!(
        fault("", "(string-char-at 1 \"é\")").code,
        "eval.string_index"
    );
    assert_eq!(
        fault("", "(substring 2 1 \"abc\")").code,
        "eval.string_index"
    );
    assert_eq!(fault("", "(int->char -1)").code, "eval.invalid_char");
    assert_eq!(
        fault("(def a (+ b 1))\n(def b (+ a 1))", "a").code,
        "eval.cyclic_init"
    );
}

#[test]
fn budgets_and_timeouts() {
    let spin = "(def spin (fn (n) (spin n)))";
    let small = Config {
        max_steps: 1000,
        timeout: Duration::from_secs(60),
        ..Config::default()
    };
    assert_eq!(
        run_with(spin, "(spin 0)", &small).0.unwrap_err().code,
        "eval.budget_exceeded"
    );
    let quick = Config {
        max_steps: u64::MAX,
        timeout: Duration::from_millis(20),
        ..Config::default()
    };
    assert_eq!(
        run_with(spin, "(spin 0)", &quick).0.unwrap_err().code,
        "eval.timeout"
    );
}

#[test]
fn primitives() {
    assert_eq!(val("", "(show (/. 7.0 2.0))"), "\"3.5\"");
    assert_eq!(val("", "(string-length \"héllo\")"), "6");
    assert_eq!(val("", "(string-char-at 1 \"abc\")"), "#\\b");
    assert_eq!(val("", "(substring 6 11 \"hello world\")"), "\"world\"");
    assert_eq!(val("", "(char->string (int->char 97))"), "\"a\"");
    assert_eq!(
        val(
            "",
            "(let ((a (array-new 2 0)) (u (array-set! 1 5 a)) (w (array-push! 7 a))) a)"
        ),
        "(array 0 5 7)"
    );
    assert_eq!(
        val("", "(let ((r (ref 1)) (u (ref-set! 2 r))) (ref-get r))"),
        "2"
    );
    assert_eq!(val("", "(compare \"abc\" \"abd\")"), "-1");
    assert_eq!(val("", "(eq (hash \"x\") (hash \"x\"))"), "true");
    assert_eq!(val("", "(not (<. 1.5 2.5))"), "false");
    assert_eq!(val("", "(int->float 2)"), "2.0");
    assert_eq!(val("", "(fn (x) x)"), "<function>");
}

#[test]
fn float_to_int_saturates() {
    assert_eq!(val("", "(float->int (/. 1.0 0.0))"), "4611686018427387903");
    assert_eq!(
        val("", "(float->int (/. -1.0 0.0))"),
        "-4611686018427387904"
    );
    assert_eq!(val("", "(float->int (/. 0.0 0.0))"), "0");
    assert_eq!(
        val("", "(float->int 4611686018427387904.0)"),
        "4611686018427387903"
    );
    assert_eq!(val("", "(float->int -2.5)"), "-2");
}

#[test]
fn allocation_is_capped() {
    assert_eq!(
        fault("", "(array-new 4611686018427387903 0)").code,
        "eval.out_of_memory"
    );
    let small = Config {
        max_alloc: 4,
        ..big()
    };
    let push = "(let ((a (array-new 4 0))) (array-push! 1 a))";
    assert_eq!(
        run_with("", push, &small).0.unwrap_err().code,
        "eval.out_of_memory"
    );
    assert_eq!(
        run_with("", "(array-length (array-new 4 0))", &small)
            .0
            .unwrap(),
        "4"
    );
    assert_eq!(
        run_with("", "(string-append \"abc\" \"de\")", &small)
            .0
            .unwrap_err()
            .code,
        "eval.out_of_memory"
    );
    assert_eq!(
        run_with("", "(string-append \"ab\" \"cd\")", &small)
            .0
            .unwrap(),
        "\"abcd\""
    );
}

#[test]
fn frame_depth_is_capped() {
    let shallow = Config {
        max_depth: 1000,
        ..big()
    };
    let f = run_with("(def f (fn (n) (+ 1 (f n))))", "(f 0)", &shallow)
        .0
        .unwrap_err();
    assert_eq!(f.code, "eval.stack_overflow");
    assert!(f.message.contains("1000"), "{}", f.message);
}

#[test]
fn fault_blame_uses_the_definition() {
    let f = fault("(def a/b (fn (x) (/ x 0)))", "(a/b 1)");
    assert_eq!(f.def, "a/b");
    let f = fault("", "((fn (g) (g 1 0)) %)");
    assert_eq!((f.code, f.def.as_str()), ("eval.div_by_zero", "expr"));
}

#[test]
fn float_primitives() {
    assert_eq!(val("", "(+. 1.5 2.25)"), "3.75");
    assert_eq!(val("", "(-. 1.5 2.25)"), "-0.75");
    assert_eq!(val("", "(<=. 1.5 1.5)"), "true");
    assert_eq!(val("", "(<=. 2.5 1.5)"), "false");
    assert_eq!(val("", "(>. 2.5 1.5)"), "true");
    assert_eq!(val("", "(>. 1.5 1.5)"), "false");
    assert_eq!(val("", "(>=. 1.5 1.5)"), "true");
    assert_eq!(val("", "(>=. 1.0 1.5)"), "false");
}

#[test]
fn memory_is_reclaimed() {
    let defs = "(data (List a) (Nil) (Cons a (List a)))\n\
        (def build (fn (n acc) (if (<= n 0) acc (build (- n 1) (Cons (show n) acc)))))\n\
        (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
        (def r (ref \"start\"))";
    // A long list of strings is built, measured and dropped.
    assert_eq!(val(defs, "(len (build 200000 (Nil)))"), "200000");
    // Stored values are counted, and replaced ones are released.
    assert_eq!(
        val(
            defs,
            "(let ((a (array-new 3 \"x\")) (u (array-set! 1 \"y\" a)) (w (array-push! \"z\" a))) (array-get 1 a))"
        ),
        "\"y\""
    );
    assert_eq!(
        val(defs, "(let ((u (ref-set! \"next\" r))) (ref-get r))"),
        "\"next\""
    );
    // Partial applications, closures capturing closures, and unused match binders.
    assert_eq!(
        val(
            defs,
            "(let ((f (fn (s t) (string-append s t))) (g (f \"a\"))) (g \"b\"))"
        ),
        "\"ab\""
    );
    assert_eq!(
        val(
            defs,
            "(match (Cons \"a\" (Cons \"b\" (Nil))) ((Cons x (Cons _ _)) x) (_ \"none\"))"
        ),
        "\"a\""
    );
}

#[test]
fn read_file_returns_a_result() {
    let dir = std::env::temp_dir().join(format!("alang-rf-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let ok = dir.join("ok.txt");
    std::fs::write(&ok, "héllo").unwrap();
    let bad = dir.join("bad.txt");
    std::fs::write(&bad, [0xff, 0xfe]).unwrap();
    let rf = |p: &str| val("", &format!("(read-file {p:?})"));
    assert_eq!(rf(ok.to_str().unwrap()), "(Ok \"héllo\")");
    assert_eq!(rf("/nonexistent/alang"), "(Err (NotFound))");
    assert_eq!(rf(bad.to_str().unwrap()), "(Err (Other \"invalid utf-8\"))");
    assert_eq!(rf(dir.to_str().unwrap()), "(Err (IsDirectory))");
    let through = format!("{}/x", ok.to_str().unwrap());
    let enotdir = std::io::Error::from_raw_os_error(20).to_string();
    assert_eq!(rf(&through), format!("(Err (Other {enotdir:?}))"));
    assert_eq!(
        val(
            "",
            "(read-file (string-append \"a\" (char->string (int->char 0))))"
        ),
        "(Err (Other \"file name contained an unexpected NUL byte\"))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn read_file_permission_denied() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("alang-rfp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("secret.txt");
    std::fs::write(&f, "x").unwrap();
    std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o000)).unwrap();
    if std::fs::read(&f).is_ok() {
        let _ = std::fs::remove_dir_all(&dir);
        return; // running as root
    }
    assert_eq!(
        val("", &format!("(read-file {:?})", f.to_str().unwrap())),
        "(Err (PermissionDenied))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn write_and_append_files() {
    let dir = std::env::temp_dir().join(format!("alang-wf-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("out.txt");
    let p = f.to_str().unwrap();
    assert_eq!(val("", &format!("(write-file \"ab\" {p:?})")), "(Ok unit)");
    assert_eq!(val("", &format!("(append-file \"cd\" {p:?})")), "(Ok unit)");
    assert_eq!(std::fs::read_to_string(&f).unwrap(), "abcd");
    assert_eq!(val("", &format!("(write-file \"x\" {p:?})")), "(Ok unit)");
    assert_eq!(std::fs::read_to_string(&f).unwrap(), "x");
    assert_eq!(
        val("", "(write-file \"\" \"/nonexistent/dir/x\")"),
        "(Err (NotFound))"
    );
    let d = dir.to_str().unwrap();
    assert_eq!(
        val("", &format!("(write-file \"\" {d:?})")),
        "(Err (IsDirectory))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `read-file-bytes` and `write-file-bytes` are `read-file` and `write-file` without UTF-8: the
/// same IoError mapping and NUL-in-path rule, and writing creates or truncates.
#[test]
fn bytes_file_io() {
    let dir = std::env::temp_dir().join(format!("alang-rfb-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("out.bin");
    let p = f.to_str().unwrap();
    assert_eq!(
        val(
            "",
            &format!(
                r#"(let ((w (write-file-bytes #x"00ff0a" {p:?}))) (Pair w (read-file-bytes {p:?})))"#
            )
        ),
        r#"(Pair (Ok unit) (Ok #x"00ff0a"))"#
    );
    assert_eq!(std::fs::read(&f).unwrap(), [0x00, 0xff, 0x0a]);
    assert_eq!(
        val("", &format!(r#"(write-file-bytes #x"61" {p:?})"#)),
        "(Ok unit)"
    );
    assert_eq!(std::fs::read(&f).unwrap(), [0x61]);
    let bad = dir.join("bad.txt");
    std::fs::write(&bad, [0xff, 0xfe]).unwrap();
    let b = bad.to_str().unwrap();
    assert_eq!(
        val("", &format!("(read-file-bytes {b:?})")),
        r#"(Ok #x"fffe")"#
    );
    assert_eq!(
        val("", &format!("(read-file {b:?})")),
        "(Err (Other \"invalid utf-8\"))"
    );
    assert_eq!(
        val("", "(read-file-bytes \"/nonexistent/alang\")"),
        "(Err (NotFound))"
    );
    let d = dir.to_str().unwrap();
    assert_eq!(
        val("", &format!("(read-file-bytes {d:?})")),
        "(Err (IsDirectory))"
    );
    assert_eq!(
        val("", &format!(r#"(write-file-bytes #x"" {d:?})"#)),
        "(Err (IsDirectory))"
    );
    let nul = "(string-append \"a\" (char->string (int->char 0)))";
    let nul_err = "(Err (Other \"file name contained an unexpected NUL byte\"))";
    assert_eq!(val("", &format!("(read-file-bytes {nul})")), nul_err);
    assert_eq!(
        val("", &format!(r#"(write-file-bytes #x"00" {nul})"#)),
        nul_err
    );
    assert_eq!(
        val("", r#"(write-file-bytes #x"" "/nonexistent/dir/x")"#),
        "(Err (NotFound))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn bytes_file_io_permission_denied() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("alang-rfbp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("ro.bin");
    std::fs::write(&f, [0u8]).unwrap();
    std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o000)).unwrap();
    if std::fs::read(&f).is_ok() {
        let _ = std::fs::remove_dir_all(&dir);
        return; // running as root
    }
    let p = f.to_str().unwrap();
    assert_eq!(
        val("", &format!("(read-file-bytes {p:?})")),
        "(Err (PermissionDenied))"
    );
    assert_eq!(
        val("", &format!(r#"(write-file-bytes #x"01" {p:?})"#)),
        "(Err (PermissionDenied))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn list_dir_and_file_info() {
    let dir = std::env::temp_dir().join(format!("alang-ld-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("b.txt"), "12345").unwrap();
    std::fs::write(dir.join("a.txt"), "").unwrap();
    let d = dir.to_str().unwrap();
    assert_eq!(
        val("", &format!("(list-dir {d:?})")),
        "(Ok (array \"a.txt\" \"b.txt\" \"sub\"))"
    );
    let b = dir.join("b.txt");
    let info = val("", &format!("(file-info {:?})", b.to_str().unwrap()));
    assert!(info.starts_with("(Ok (FileInfo 5 false "), "{info}");
    let sub = val(
        "",
        &format!("(file-info {:?})", dir.join("sub").to_str().unwrap()),
    );
    assert!(sub.starts_with("(Ok (FileInfo "), "{sub}");
    assert!(sub.contains(" true "), "{sub}");
    assert_eq!(
        val("", "(list-dir \"/nonexistent/alang\")"),
        "(Err (NotFound))"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

fn real() -> Config {
    Config {
        real_clock: true,
        ..big()
    }
}

#[test]
fn the_virtual_clock_jumps() {
    let t = std::time::Instant::now();
    assert_eq!(val("", "(sleep 60000)"), "unit");
    assert!(t.elapsed() < Duration::from_secs(1), "sleep did not wait");
    assert_eq!(val("", "(sleep -5)"), "unit");
    assert_eq!(
        val(
            "",
            "(let ((a (now-ms)) (u (sleep 20)) (b (now-ms))) (- b a))"
        ),
        "20"
    );
    assert_eq!(val("", "(let ((u (sleep 60000))) (now-ms))"), "60000");
    let wall: i64 = val("", "(wall-ms)").parse().unwrap();
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_millis() as i64;
    assert!((now - wall).abs() < 5_000, "{wall} vs {now}");
    let later: i64 = val("", "(let ((u (sleep 3600000))) (wall-ms))")
        .parse()
        .unwrap();
    assert!(
        later - now >= 3_600_000 - 5_000,
        "virtual wall time moved with the clock"
    );
}

#[test]
fn the_clock_stays_in_the_int_range() {
    let max = alang_syntax::INT_MAX.to_string();
    let sleeps = "(u (sleep 4611686018427387903)) (v (sleep 4611686018427387903))";
    assert_eq!(val("", &format!("(let ({sleeps}) (now-ms))")), max);
    assert_eq!(val("", &format!("(let ({sleeps}) (wall-ms))")), max);
}

#[test]
fn the_real_clock_sleeps() {
    let t = std::time::Instant::now();
    assert_eq!(run_with("", "(sleep 30)", &real()).0.unwrap(), "unit");
    assert!(t.elapsed() >= Duration::from_millis(30));
    let r = run_with(
        "",
        "(let ((a (now-ms)) (u (sleep 20)) (b (now-ms))) (>= (- b a) 20))",
        &real(),
    );
    assert_eq!(r.0.unwrap(), "true");
}

#[test]
fn sleeping_past_the_deadline_times_out() {
    let cfg = Config {
        timeout: Duration::from_millis(50),
        ..real()
    };
    let t = std::time::Instant::now();
    let (r, _) = run_with("", "(sleep 10000)", &cfg);
    assert_eq!(r.unwrap_err().code, "eval.timeout");
    assert!(t.elapsed() < Duration::from_secs(5));
}

#[test]
fn environment_primitives() {
    let expect = match std::env::var("PATH") {
        Ok(p) => format!("(Some {p:?})"),
        Err(_) => "(None)".to_string(),
    };
    assert_eq!(val("", "(env-var \"PATH\")"), expect);
    assert_eq!(val("", "(env-var \"ALANG_SURELY_UNSET_VAR\")"), "(None)");
    assert_eq!(val("", "(env-var \"\")"), "(None)");
    assert_eq!(val("", "(env-var \"A=B\")"), "(None)");
    let cwd = std::env::current_dir().unwrap();
    assert_eq!(val("", "(cwd)"), format!("{:?}", cwd.to_str().unwrap()));
}
