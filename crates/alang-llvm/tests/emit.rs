#![allow(clippy::result_large_err)]

use alang_interp::Word;
use alang_llvm::*;
use alang_lower::{Const, Op, Program, Stmt, lower};
use alang_store::Codebase;
use alang_syntax::parse_expr;
use alang_types::check_expr;

fn program(defs: &str, expr: &str) -> Program {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let p = lower(&c, &cx.convert(&d).unwrap()).unwrap();
    p.validate().unwrap();
    p
}

#[test]
fn constants_use_the_interpreters_encoding() {
    assert_eq!(const_word(&Const::Int(-5)), Some(Word::int(-5).0 as i64));
    assert_eq!(
        const_word(&Const::Char('é')),
        Some(Word::char('é').0 as i64)
    );
    assert_eq!(
        const_word(&Const::Bool(true)),
        Some(Word::bool(true).0 as i64)
    );
    assert_eq!(const_word(&Const::Unit), Some(Word::UNIT.0 as i64));
    assert_eq!(const_word(&Const::Ctor(7)), Some(Word::ctor(7).0 as i64));
    assert_eq!(const_word(&Const::Str("s".into())), None);
    assert_eq!(const_word(&Const::Bytes(vec![0])), None);
}

#[test]
fn emits_functions_calls_joins_and_tables() {
    let defs = "(data (List a) (Nil) (Cons a (List a)))\n\
        (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
        (def loop (fn (n) (if (<= n 0) \"done\" (loop (- n 1)))))\n\
        (def two (+ 1 1))";
    let p = program(
        defs,
        "(+ two (+ (len (Cons 1 (Nil))) (if (eq (loop 3) \"x\") 1 2)))",
    );
    let ll = emit(&p).unwrap();
    for needle in [
        "define internal tailcc i64 @f",
        "tail call tailcc i64 @f",
        "phi i64",
        "call i64 @rt_ctor_tag(",
        "= add i64 %v",
        "call i64 @rt_str_lit(",
        "define internal tailcc i64 @global0(i32 %fid)",
        "invoke tailcc i64 @global0(i32 ",
        "load atomic i64, ptr @gs0 acquire, align 8",
        "call i64 @rt_global(i32 %fid, ptr @gs0, ptr @g0, ptr @ginit0, ptr @gn0)",
        "define internal i64 @ginit0()",
        "@alang_ctor_names = constant [30 x ptr]",
        "@alang_global_count = constant i64 1",
        "define i64 @alang_entry()",
        "define i64 @alang_apply(i64 %c, i64 %a)",
        "c\"Cons\\00\"",
    ] {
        assert!(ll.contains(needle), "missing {needle:?} in\n{ll}");
    }
    // Prelude ids follow the 2 user constructors but, in hash order, not declaration order.
    assert_eq!(p.prelude.len(), 28);
    for (i, name) in alang_lower::PRELUDE_CTORS.iter().enumerate() {
        assert_eq!(p.ctors[p.prelude[i] as usize].name, *name);
    }
    let ids: Vec<String> = p.prelude.iter().map(|i| format!("i32 {i}")).collect();
    let table = format!(
        "@alang_prelude_ctors = constant [28 x i32] [{}]",
        ids.join(", ")
    );
    assert!(ll.contains(&table), "missing {table:?} in\n{ll}");
}

#[test]
fn closures_go_through_the_function_pointer() {
    let ll = emit(&program("", "((fn (x) (fn (y) x)) 1 2)")).unwrap();
    assert!(ll.contains("call ptr @rt_closure_fn("));
    assert!(ll.contains("call i64 @rt_alloc_closure("));
    assert!(ll.contains("tail call tailcc i64 %"));
}

/// When clang is available, every emitted module must at least compile to an object file.
#[test]
fn emitted_ir_is_accepted_by_clang() {
    let Some(clang) = find_clang() else {
        eprintln!("warning: clang not found; skipping");
        return;
    };
    let tmp = tempfile::Builder::new()
        .prefix("alang-emit-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let cases = [
        ("", "(+ 1 2)"),
        (
            "(data (List a) (Nil) (Cons a (List a)))\n(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))",
            "(len (Cons \"a\" (Nil)))",
        ),
        ("", "(match \"hi\" (\"hi\" 1.5) (_ 2.5))"),
        ("(def add (fn (a b) (+ a b)))", "(let ((f (add 1))) (f 2))"),
        ("(def r (ref 0))", "(ref-get r)"),
    ];
    for (i, (defs, expr)) in cases.iter().enumerate() {
        let path = dir.join(format!("m{i}.ll"));
        std::fs::write(&path, emit(&program(defs, expr)).unwrap()).unwrap();
        let o = std::process::Command::new(&clang)
            .args(["-c", "-x", "ir", "-o"])
            .arg(dir.join(format!("m{i}.o")))
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "{expr}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
}

/// A constructor's arity is stored in 16 bits: more fields is an emit error, not a truncation.
#[test]
fn alloc_arity_must_fit_16_bits() {
    let with_fields = |n: usize| {
        let mut p = program("", "1");
        let f = &mut p.funs[p.entry as usize];
        let v = f.vars;
        f.vars += 1;
        f.blocks[0].stmts.push(Stmt::Let(
            v,
            Op::Alloc {
                ctor: 0,
                fields: vec![0; n],
            },
        ));
        emit(&p)
    };
    assert!(with_fields(65535).is_ok());
    let e = with_fields(65536).unwrap_err();
    assert!(e.contains("65536 fields"), "{e}");
}

#[test]
fn runtime_prelude_enum_matches_prelude_ctors() {
    let rt = include_str!("../runtime.c");
    let start = rt.find("P_NONE").expect("P_ enum");
    let body = &rt[start..start + rt[start..].find('}').unwrap()];
    let names: Vec<String> = body
        .split(',')
        .map(|t| t.trim())
        .filter(|t| !t.is_empty())
        .map(|t| {
            t.strip_prefix("P_")
                .unwrap()
                .split('_')
                .map(|w| {
                    let w = w.to_lowercase();
                    let mut cs = w.chars();
                    cs.next()
                        .unwrap()
                        .to_uppercase()
                        .chain(cs)
                        .collect::<String>()
                })
                .collect::<String>()
        })
        .collect();
    assert_eq!(names, alang_lower::PRELUDE_CTORS);
    let stub = format!("alang_prelude_ctors[{}];", alang_lower::PRELUDE_CTORS.len());
    assert!(rt.contains(&stub), "FMT_TEST stub size must be {stub}");
}

/// Non-tail calls that can unwind are invokes whose cleanup pad decs what the frame owns there
/// (alang_lower::owned_at); tail calls stay `tail call`s; non-raising prims stay `call`s.
#[test]
fn calls_that_can_unwind_get_landing_pads() {
    let defs = "(def f (fn (s n) (if (<= n 0) s (let ((k (/ 10 n)) (t (f s (- n 1)))) (string-append t s)))))";
    let p = program(defs, "(f \"x\" 3)");
    let ll = emit(&p).unwrap();
    assert!(ll.contains("personality ptr @__gcc_personality_v0"), "{ll}");
    assert!(ll.contains("invoke tailcc i64 @f"), "{ll}");
    assert!(ll.contains("invoke i64 @rt_p_div("), "{ll}");
    assert!(ll.contains("icmp sle i64"), "{ll}");
    assert!(
        ll.contains("landingpad { ptr, i32 }\n          cleanup"),
        "{ll}"
    );
    assert!(ll.contains("resume { ptr, i32 }"), "{ll}");
    assert!(ll.contains("attributes #0 = { uwtable }"), "{ll}");
    // Each pad decs exactly owned_at, scalars aside, at its call site.
    let (mut pads, mut decing) = (0, 0);
    let sc = alang_lower::scalars(&p);
    for (fid, f) in p.funs.iter().enumerate() {
        let live = alang_lower::liveness(f);
        let text = fun_text(&ll, fid);
        for (bi, b) in f.blocks.iter().enumerate() {
            for j in 0..b.stmts.len() {
                let label = format!("\nlp{bi}_{j}:\n");
                let Some(at) = text.find(&label) else {
                    continue;
                };
                let pad = &text[at..];
                let pad = &pad[..pad.find("resume").unwrap()];
                let mut decs: Vec<u32> = pad
                    .lines()
                    .filter_map(|l| l.trim().strip_prefix("call void @rt_dec(i64 %v"))
                    .map(|r| r.trim_end_matches(')').parse().unwrap())
                    .collect();
                decs.sort();
                let want: Vec<u32> = alang_lower::owned_at(f, &live, bi as u32, j + 1)
                    .into_iter()
                    .filter(|&v| !sc.get(fid as u32, v))
                    .collect();
                assert_eq!(decs, want, "f{fid} lp{bi}_{j}");
                pads += 1;
                decing += usize::from(!decs.is_empty());
            }
        }
    }
    // `/`, the recursive call and `string-append`'s neighbours: at least the first two.
    assert!(pads >= 2, "{ll}");
    // `s` is live across the recursive call, so some pad must release it.
    assert!(decing >= 1, "{ll}");
}

/// Invokes split blocks, so a phi must name the block its predecessor's jump ends up in; the
/// module must still compile.
#[test]
fn phis_after_invokes_compile() {
    let Some(clang) = find_clang() else {
        eprintln!("warning: clang not found; skipping");
        return;
    };
    let tmp = tempfile::Builder::new()
        .prefix("alang-emit-phi-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let defs = "(def g (fn (n) (if (<= n 0) n (let ((k (/ 10 n)) (t (g (- n 1)))) (+ k (if (< t 3) (/ t 1) (g t)))))))";
    let path = dir.join("m.ll");
    std::fs::write(&path, emit(&program(defs, "(g 4)")).unwrap()).unwrap();
    let o = std::process::Command::new(&clang)
        .args(["-c", "-x", "ir", "-o"])
        .arg(dir.join("m.o"))
        .arg(&path)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
}

/// The text of `define … @f{id}(` up to its closing brace (not a call to it).
fn fun_text(ll: &str, id: usize) -> &str {
    let start = ll
        .find(&format!("define internal tailcc i64 @f{id}("))
        .unwrap();
    &ll[start..start + ll[start..].find("\n}\n").unwrap()]
}

/// P1 F3: Int arithmetic, comparisons, `not` and the `if` payload are inline IR, not runtime
/// calls.
#[test]
fn int_primitives_are_inline_ir() {
    let p = program(
        "(def f (fn (a b) (if (not (< a b)) (+ (* a b) (- a b)) (if (>= a b) 1 2))))",
        "(f 7 2)",
    );
    let ll = emit(&p).unwrap();
    let id = p.funs.iter().position(|f| f.name == "f").unwrap();
    let text = fun_text(&ll, id);
    for gone in [
        "@rt_p_add(",
        "@rt_p_sub(",
        "@rt_p_mul(",
        "@rt_p_lt(",
        "@rt_p_ge(",
        "@rt_p_not(",
        "@rt_payload(",
    ] {
        assert!(!text.contains(gone), "{gone} in\n{text}");
    }
    for kept in ["icmp slt i64", "icmp sge i64", "mul i64", "xor i64"] {
        assert!(text.contains(kept), "no {kept} in\n{text}");
    }
}

/// P1 F3: `/` and `%` are `sdiv`/`srem` on the untagged values. Only a zero divisor calls the
/// runtime, which faults through the site's landing pad.
#[test]
fn div_and_rem_are_inline_with_a_faulting_slow_path() {
    let p = program(
        "(def f (fn (s a b) (let ((q (/ a b)) (r (% a b))) (string-append s (show (+ q r))))))",
        "(f \"x\" 7 2)",
    );
    let ll = emit(&p).unwrap();
    let id = p.funs.iter().position(|f| f.name == "f").unwrap();
    let text = fun_text(&ll, id);
    for kept in [
        "sdiv i64",
        "srem i64",
        "invoke i64 @rt_p_div(i32 ",
        "invoke i64 @rt_p_rem(i32 ",
        "unreachable",
    ] {
        assert!(text.contains(kept), "no {kept} in\n{text}");
    }
}

/// P1 F3: `eq` with an Int, Bool, Char or Unit operand is an `icmp`, with no landing pad. `eq`
/// on Strings still invokes the runtime.
#[test]
fn eq_on_scalars_is_an_icmp() {
    let p = program(
        "(def p (fn (n d) (eq (% n d) 0)))\n(def q (fn (x y) (eq x y)))",
        "(let ((a (p 7 2))) (q \"a\" \"b\"))",
    );
    let ll = emit(&p).unwrap();
    let at = |name: &str| p.funs.iter().position(|f| f.name == name).unwrap();
    let pt = fun_text(&ll, at("p"));
    assert!(
        !pt.contains("@rt_p_eq(") && pt.contains("icmp eq i64"),
        "{pt}"
    );
    let qt = fun_text(&ll, at("q"));
    assert!(qt.contains("invoke i64 @rt_p_eq("), "{qt}");
}

/// P1 F4: a loop over Ints does no reference counting; a String parameter keeps its counting.
#[test]
fn scalar_variables_get_no_reference_counting() {
    let p = program(
        "(def go (fn (i n acc) (if (>= i n) acc (go (+ i 1) n (+ acc i)))))\n\
         (def twice (fn (s n) (if (<= n 0) s (twice (string-append s s) (- n 1)))))",
        "(let ((a (go 0 10 0))) (twice \"x\" 2))",
    );
    let ll = emit(&p).unwrap();
    let at = |name: &str| p.funs.iter().position(|f| f.name == name).unwrap();
    let go = fun_text(&ll, at("go"));
    assert!(!go.contains("@rt_inc(") && !go.contains("@rt_dec("), "{go}");
    let twice = fun_text(&ll, at("twice"));
    assert!(
        twice.contains("@rt_dec(") || twice.contains("@rt_inc("),
        "{twice}"
    );
}

/// P2: a direct `array-get`, `array-length` and `array-set!` of a scalar are inline IR (an
/// unsigned bounds check, then the packed and word layouts); `array-set!` of a String keeps the
/// counting call to rt_p_array_set. P3: `m` is a Bool site, so it has only the packed path; `g`
/// is polymorphic and keeps the layout-flag branch.
#[test]
fn array_get_and_set_are_inline() {
    let p = program(
        "(def m (fn (a j) (array-set! j false a)))\n(def w (fn (a j) (array-set! j \"x\" a)))\n\
         (def g (fn (a j) (array-get j a)))\n(def n (fn (a) (array-length a)))",
        "(let ((u (m (array-new 3 true) 1)) (x (g (array-new 2 \"y\") 0)) (k (n (array-new 2 0)))) \
         (w (array-new 2 \"y\") 0))",
    );
    let ll = emit(&p).unwrap();
    let at = |name: &str| p.funs.iter().position(|f| f.name == name).unwrap();
    let (mt, gt, nt) = (
        fun_text(&ll, at("m")),
        fun_text(&ll, at("g")),
        fun_text(&ll, at("n")),
    );
    for (t, gone) in [
        (mt, "@rt_p_array_set_imm("),
        (mt, "@rt_p_array_set("),
        (gt, "@rt_p_array_get("),
        (nt, "@rt_p_array_length("),
    ] {
        assert!(!t.contains(gone), "{gone} in\n{t}");
    }
    for t in [mt, gt] {
        for kept in ["icmp ult i64", "@rt_array_oob(i32 ", "unreachable"] {
            assert!(t.contains(kept), "no {kept} in\n{t}");
        }
    }
    assert!(gt.contains("load i16"), "{gt}");
    assert!(!mt.contains("load i16"), "{mt}");
    // The packed get makes a Bool word (bit << 5 | 6); the word get counts what it read.
    assert!(gt.contains("shl i64") && gt.contains("or i64"), "{gt}");
    assert!(gt.contains("call void @rt_inc(i64 "), "{gt}");
    // The packed set rewrites one byte; a Bool site has no word store.
    assert!(
        mt.contains("store i8 ") && !mt.contains("store i64 "),
        "{mt}"
    );
    let wt = fun_text(&ll, at("w"));
    assert!(wt.contains("invoke i64 @rt_p_array_set(i32 "), "{wt}");
}

/// P3: a site whose element type is known emits one layout: Bool sites only the packed path, Int
/// sites only the word path without rt_inc (`si2`'s value is not known scalar: its function is
/// entered through a closure, yet the Int site stores it inline), String sites the word path with
/// rt_inc (and the counting call for a non-scalar set); no flag load at any of them. A
/// polymorphic site keeps P2's flag branch.
#[test]
fn known_element_types_skip_the_layout_flag() {
    let p = program(
        "(def gb (fn (a) (if (array-get 0 a) 1 0)))\n(def sb (fn (a) (array-set! 0 false a)))\n\
         (def gi (fn (a) (+ 1 (array-get 0 a))))\n(def si (fn (a x) (array-set! 0 (+ x 1) a)))\n\
         (def si2 (fn (a x) (if (< x 0) unit (array-set! 0 x a))))\n\
         (def gs (fn (a) (string-append \"\" (array-get 0 a))))\n\
         (def ss (fn (a s) (array-set! 0 (string-append \"\" s) a)))\n(def gp (fn (a i) (array-get i a)))",
        "(let ((b (array-new 1 true)) (x (gb b)) (y (sb b)) (i (array-new 1 0)) (z (gi i)) (w (si i 2)) \
           (w2 ((fn (f) (f i 3)) si2)) (s (array-new 1 \"s\")) (v (gs s)) (u (ss s \"t\")) (t (gp b 0))) unit)",
    );
    let ll = emit(&p).unwrap();
    let at = |name: &str| fun_text(&ll, p.funs.iter().position(|f| f.name == name).unwrap());
    for name in ["gb", "sb", "gi", "si", "si2", "gs", "ss"] {
        let t = at(name);
        assert!(!t.contains("load i16"), "flag load in {name}\n{t}");
        assert!(
            !t.contains("%apk") && !t.contains("%awd"),
            "layout branch in {name}\n{t}"
        );
        if name == "ss" {
            continue; // a String set keeps the counting call, which checks the bounds itself
        }
        assert!(
            t.contains("icmp ult i64") && t.contains("@rt_array_oob(i32 "),
            "{name}\n{t}"
        );
    }
    for name in ["gb", "sb"] {
        assert!(
            !at(name).contains("getelementptr inbounds i64, ptr"),
            "word path in {name}"
        );
    }
    for name in ["gi", "si", "si2", "gs", "ss"] {
        assert!(
            !at(name).contains("load i8") && !at(name).contains("store i8"),
            "packed path in {name}"
        );
    }
    assert!(!at("gi").contains("@rt_inc("), "{}", at("gi"));
    assert!(!at("gb").contains("@rt_p_array_get("), "{}", at("gb"));
    for name in ["si", "si2"] {
        assert!(!at(name).contains("@rt_p_array_set"), "{}", at(name));
    }
    assert!(at("gs").contains("call void @rt_inc(i64 "), "{}", at("gs"));
    assert!(
        at("ss").contains("invoke i64 @rt_p_array_set(i32 "),
        "{}",
        at("ss")
    );
    let gp = at("gp");
    assert!(
        gp.contains("load i16") && gp.contains("call void @rt_inc(i64 "),
        "{gp}"
    );
}

/// P4: a `Char` site reads and writes a packed (Array Char)'s 32-bit code points directly (no
/// flag load, no runtime call, never counted); a polymorphic site switches three ways on the
/// layout flag: words by default, `1` bits, `2` 32-bit code points.
#[test]
fn char_sites_use_the_u32_path_and_any_sites_switch_three_ways() {
    let p = program(
        "(def gc (fn (a) (char->int (array-get 0 a))))\n(def sc (fn (a) (array-set! 0 #\\b a)))\n\
         (def gp (fn (a i) (array-get i a)))\n(def sp (fn (a i x) (array-set! i x a)))",
        "(let ((c (array-new 2 #\\a)) (x (gc c)) (y (sc c)) (z (gp c 1)) (w (sp c 0 #\\z))) unit)",
    );
    let ll = emit(&p).unwrap();
    let at = |name: &str| fun_text(&ll, p.funs.iter().position(|f| f.name == name).unwrap());
    let gc = at("gc");
    assert!(gc.contains("load i32"), "{gc}");
    for gone in [
        "load i16",
        "getelementptr inbounds i64",
        "@rt_p_array_get(",
        "@rt_inc(",
    ] {
        assert!(!gc.contains(gone), "{gone} in\n{gc}");
    }
    assert!(gc.contains("@rt_array_oob(i32 "), "{gc}");
    let sc = at("sc");
    assert!(sc.contains("store i32"), "{sc}");
    for gone in ["load i16", "store i64", "store i8", "@rt_p_array_set"] {
        assert!(!sc.contains(gone), "{gone} in\n{sc}");
    }
    for name in ["gp", "sp"] {
        let t = at(name);
        assert!(t.contains("switch i16"), "no switch in {name}\n{t}");
        assert!(
            !t.contains("icmp ne i16"),
            "two-way flag branch in {name}\n{t}"
        );
        let sw = &t[t.find("switch i16").unwrap()..];
        let sw = &sw[..sw.find(']').unwrap()];
        assert!(
            sw.contains("i16 1, label %apk") && sw.contains("i16 2, label %au4"),
            "{sw}"
        );
        assert!(sw.contains("label %awd"), "{sw}");
    }
    let gp = at("gp");
    assert!(gp.contains("load i32") && gp.contains("phi i64"), "{gp}");
    // The default (words) arm is the likely one.
    assert!(
        ll.contains("!{!\"branch_weights\", i32 2000, i32 1, i32 1}"),
        "no switch weights"
    );
}

/// P2: inside a try region (a `catch-fault` body) the failed bounds check invokes rt_array_oob,
/// unwinding through the site's landing pad, which releases what the frame owns there. Both
/// sites are monomorphic `Elem::Bool` sites, so this is also the emit-level check that a P3
/// statically typed site keeps its landing pad.
#[test]
fn array_bounds_failure_unwinds_through_the_sites_pad() {
    let p = program(
        "(def f (fn (s a i) (let ((x (array-get i a)) (u (array-set! i true a))) (string-append s (show x)))))",
        "(catch-fault (fn () (f \"x\" (array-new 2 false) 5)))",
    );
    let ll = emit(&p).unwrap();
    let id = p.funs.iter().position(|f| f.name == "f").unwrap();
    let text = fun_text(&ll, id);
    let s_var = p.funs[id].params[0];
    let lines: Vec<&str> = text.lines().collect();
    let mut oobs = 0;
    for (k, l) in lines.iter().enumerate() {
        if !l.contains("@rt_array_oob(") {
            continue;
        }
        assert!(
            l.trim_start().starts_with("invoke void @rt_array_oob(i32 "),
            "{l}\n{text}"
        );
        let pad = lines[k + 1]
            .split("unwind label %")
            .nth(1)
            .unwrap_or_else(|| panic!("no unwind label after {l}\n{text}"));
        let pad_at = text
            .find(&format!("\n{pad}:\n"))
            .unwrap_or_else(|| panic!("no pad {pad}\n{text}"));
        let body = &text[pad_at..];
        let body = &body[..body.find("resume").unwrap()];
        assert!(body.contains("landingpad"), "{body}");
        // `s` is owned across both array sites: the pad decs its variable.
        let decs: Vec<u32> = body
            .lines()
            .filter_map(|l| l.trim().strip_prefix("call void @rt_dec(i64 %v"))
            .map(|r| r.trim_end_matches(')').parse().unwrap())
            .collect();
        assert!(
            decs.contains(&s_var),
            "s is %v{s_var}, decs {decs:?}\n{body}"
        );
        oobs += 1;
    }
    assert_eq!(oobs, 2, "{text}");
}

/// P2: `array-length` is inline: a load of `len`, retagged as an Int (`len << 1 | 1`), with no
/// runtime call.
#[test]
fn array_length_is_inline() {
    let p = program("(def n (fn (a) (array-length a)))", "(n (array-new 2 0))");
    let ll = emit(&p).unwrap();
    let id = p.funs.iter().position(|f| f.name == "n").unwrap();
    let text = fun_text(&ll, id);
    assert!(!text.contains("@rt_p_array_length("), "{text}");
    for kept in ["load i64, ptr ", "shl i64 ", "or i64 "] {
        assert!(text.contains(kept), "no {kept:?} in\n{text}");
    }
    let shl = text.lines().find(|l| l.contains("= shl i64 ")).unwrap();
    assert!(shl.trim_end().ends_with(", 1"), "{shl}");
    let or = text.lines().find(|l| l.contains("= or i64 ")).unwrap();
    assert!(or.trim_end().ends_with(", 1"), "{or}");
}

/// `entry` lowered as a native build lowers it (`prepare` at `Phase::Build`).
fn build_program(defs: &str, entry: &str) -> Program {
    phase_program(defs, entry, alang_interp::Phase::Build)
}

/// `entry` lowered as the interpreter lowers it (`prepare` at `Phase::Eval`).
fn eval_program(defs: &str, entry: &str) -> Program {
    phase_program(defs, entry, alang_interp::Phase::Eval)
}

/// `entry` lowered by `prepare` at `phase`.
fn phase_program(defs: &str, entry: &str, phase: alang_interp::Phase) -> Program {
    use alang_interp::{Budget, CapturedIo, Config, Expansions, prepare};
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap();
    let cx = c.eval_context().unwrap();
    let d = cx
        .convert(&check_expr(cx.env(), &parse_expr(entry).unwrap()).unwrap())
        .unwrap();
    let config = Config::default();
    let p = prepare(
        &c,
        &cx,
        &d,
        phase,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    p.validate().unwrap();
    p
}

/// P4: a native build clones a polymorphic array function per element class: called at
/// `(Array Bool)` and `(Array Int)`, `pg` gets a packed-only clone (no flag load, no word path)
/// and a word clone that copies an Int without `rt_inc`, besides the generic function, whose
/// site switches on the layout flag. A call in a splice definition's expanded body (`pc`) gets
/// a clone too: at `(Array Char)`, the code-point path only.
#[test]
fn native_builds_specialise_polymorphic_array_code() {
    let p = build_program(
        "(def pg : (forall (a) (-> (Array a) Int (! [st exn div] a))) (fn (a i) (array-get i a)))\n\
         (def pc : (-> (Array Char) Char (! [st exn div] Char)) (splice (quote (fn (a d) (pg a 0)))))",
        "(let ((b (pg (array-new 2 true) 1)) (n (pg (array-new 2 7) 0)) (c (pc (array-new 1 #\\a) #\\b))) unit)",
    );
    let ll = emit(&p).unwrap();
    let pgs: Vec<&str> = (0..p.funs.len())
        .filter(|&i| p.funs[i].name == "pg")
        .map(|i| fun_text(&ll, i))
        .collect();
    assert_eq!(pgs.len(), 4, "{ll}");
    let generic = pgs.iter().filter(|t| t.contains("switch i16")).count();
    assert_eq!(generic, 1, "{pgs:#?}");
    let packed = pgs.iter().filter(|t| {
        !t.contains("load i16")
            && t.contains("load i8")
            && !t.contains("getelementptr inbounds i64, ptr")
    });
    assert_eq!(packed.count(), 1, "{pgs:#?}");
    let words = pgs.iter().filter(|t| {
        !t.contains("load i16")
            && t.contains("getelementptr inbounds i64, ptr")
            && !t.contains("@rt_inc(")
    });
    assert_eq!(words.count(), 1, "{pgs:#?}");
    let chars = pgs
        .iter()
        .filter(|t| !t.contains("load i16") && t.contains("load i32"));
    assert_eq!(chars.count(), 1, "{pgs:#?}");
}

/// P4: the interpreter's lowering (`Phase::Eval`) never specialises: the program
/// `native_builds_specialise_polymorphic_array_code` builds with four `pg`s has one there.
#[test]
fn the_interpreter_does_not_specialise_polymorphic_array_code() {
    let p = eval_program(
        "(def pg : (forall (a) (-> (Array a) Int (! [st exn div] a))) (fn (a i) (array-get i a)))\n\
         (def pc : (-> (Array Char) Char (! [st exn div] Char)) (splice (quote (fn (a d) (pg a 0)))))",
        "(let ((b (pg (array-new 2 true) 1)) (n (pg (array-new 2 7) 0)) (c (pc (array-new 1 #\\a) #\\b))) unit)",
    );
    let pgs = p.funs.iter().filter(|f| f.name == "pg").count();
    assert_eq!(pgs, 1);
}

/// P4: the clone counts behind differential.rs's `polymorphic_array_code_matches_the_interpreter`
/// (a similar program): `pair-at` at 16 class combinations gets the cap of 8 clones besides its
/// generic function, and the transitively called `afold-from` and the unannotated
/// self-recursive `ufold` are cloned too.
#[test]
fn polymorphic_array_code_is_specialised_up_to_the_cap() {
    let defs = "\
        (def afold-from : (forall (a b e) (-> (-> b a (! e b)) b (Array a) Int (! [st exn div | e] b))) \
          (fn (f acc a i) (if (>= i (array-length a)) acc (afold-from f (f acc (array-get i a)) a (+ i 1)))))\n\
        (def afold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b))) (fn (f acc a) (afold-from f acc a 0)))\n\
        (def ufold (fn (f acc a i) (if (>= i (array-length a)) acc (ufold f (f acc (array-get i a)) a (+ i 1)))))\n\
        (def pair-at : (forall (a b) (-> (Array a) (Array b) Int (! [st exn div] (Pair a b)))) (fn (x y i) (Pair (array-get i x) (array-get i y))))\n";
    let arrays = [
        "(array-new 3 true)",
        "(array-new 3 5)",
        "(array-new 3 #\\c)",
        "(array-new 3 \"q\")",
    ];
    let mut binds = Vec::new();
    for x in arrays {
        for y in arrays {
            binds.push(format!("(pair-at {x} {y} 2)"));
        }
        binds.push(format!("(afold (fn (k y) (+ k 1)) 0 {x})"));
        binds.push(format!("(ufold (fn (k y) (+ k 1)) 0 {x} 0)"));
    }
    let body: Vec<String> = binds
        .iter()
        .enumerate()
        .map(|(i, e)| format!("(u{i} {e})"))
        .collect();
    let p = build_program(defs, &format!("(let ({}) unit)", body.join(" ")));
    let count = |name: &str| p.funs.iter().filter(|f| f.name == name).count();
    assert_eq!(count("pair-at"), 9);
    assert!(count("afold-from") > 1, "{}", count("afold-from"));
    assert!(count("ufold") > 1, "{}", count("ufold"));
}
