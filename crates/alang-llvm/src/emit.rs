//! Low IR → one textual LLVM IR module. Every function is `tailcc i64` over `i64` words; block
//! parameters become phis; primitives, reference counting and allocation are runtime calls
//! (runtime.c). See the Plan 6 design for the ABI.

use std::collections::HashMap;
use std::fmt::Write;

use alang_lower::{
    BlockId, Const, Elem, Fun, FunId, Global, Op, Prim, Program, Scalars, Stmt, Term, Var,
    liveness, owned_at, scalars,
};

/// Heap tags from here up are the runtime's own object kinds (14-bit tags; the header's top two
/// bits are the mutable and shared flags); constructor ids stay below.
pub const FIRST_RESERVED_TAG: usize = 0x3FF0;

fn int_word(n: i64) -> i64 {
    (((n as u64) << 1) | 1) as i64
}

fn imm_word(kind: u64, payload: u64) -> i64 {
    ((payload << 5) | (kind << 2) | 0b10) as i64
}

/// The word of a Bool (runtime.c's `mk_bool`: true is 38, false is 6).
fn bool_word(b: bool) -> i64 {
    imm_word(1, b as u64)
}

/// The word of an immediate constant (`None` for strings and floats, which allocate).
pub fn const_word(c: &Const) -> Option<i64> {
    Some(match c {
        Const::Int(n) => int_word(*n),
        Const::Char(c) => imm_word(0, *c as u64),
        Const::Bool(b) => imm_word(1, *b as u64),
        Const::Unit => imm_word(2, 0),
        Const::Ctor(id) => imm_word(3, *id as u64),
        Const::Str(_) | Const::Float(_) | Const::Bytes(_) => return None,
    })
}

/// `StringAppend` → `rt_p_string_append`.
fn prim_symbol(p: Prim) -> String {
    let mut s = String::from("rt_p_");
    for (i, ch) in format!("{p:?}").chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 {
                s.push('_');
            }
            s.push(ch.to_ascii_lowercase());
        } else {
            s.push(ch);
        }
    }
    s
}

/// Whether a statement is emitted as an `invoke` with a cleanup landing pad (C4 plan, B2):
/// every non-tail call, every primitive that is a yield point or raises a task-local fault, and
/// `handle` and `perform` (V7: both run code that may fault, and both are drop points).
fn may_unwind(st: &Stmt) -> bool {
    match st {
        Stmt::Let(
            _,
            Op::Call { .. }
            | Op::CallClosure { .. }
            | Op::Global(_)
            | Op::Handle { .. }
            | Op::Perform { .. },
        ) => true,
        Stmt::Let(_, Op::Prim { prim, .. }) => prim.may_unwind(),
        _ => false,
    }
}

/// A call site that may unwind: statement `stmt` of block `block`. Its invoke continues at
/// `b{block}_{stmt}` and unwinds to the pad `lp{block}_{stmt}`.
struct Site {
    block: usize,
    stmt: usize,
}

/// An LLVM `c"..."` body for raw bytes.
fn c_string(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes {
        if b.is_ascii_graphic() && *b != b'"' && *b != b'\\' || *b == b' ' {
            s.push(*b as char);
        } else {
            let _ = write!(s, "\\{b:02X}");
        }
    }
    s
}

pub fn emit(p: &Program) -> Result<String, String> {
    if p.ctors.len() >= FIRST_RESERVED_TAG {
        return Err(format!(
            "{} constructors exceed the runtime's tag space",
            p.ctors.len()
        ));
    }
    let mut e = Emitter {
        sc: scalars(p),
        ..Emitter::default()
    };
    for (i, f) in p.funs.iter().enumerate() {
        e.fun(i as FunId, f)?;
    }
    for (i, g) in p.globals.iter().enumerate() {
        e.global(i, g);
    }
    Ok(e.finish(p))
}

#[derive(Default)]
struct Emitter {
    out: String,
    /// String constants, emitted as `@s{i}`.
    strings: Vec<Vec<u8>>,
    tmp: usize,
    /// The current function's landing pads, appended before its closing brace.
    pads: String,
    /// Which variables always hold an Int, Bool, Char or Unit word (P1).
    sc: Scalars,
}

/// The most words any `handle` (its clauses) or `perform` (its arguments) of `f` passes by
/// memory: the size of the function's `%hargs` buffer, an entry-block alloca that the runtime
/// copies out of at once, so every site shares it.
fn hargs_len(f: &Fun) -> usize {
    f.blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .map(|st| match st {
            Stmt::Let(_, Op::Handle { clauses, .. }) => clauses.len(),
            Stmt::Let(_, Op::Perform { args, .. }) => args.len(),
            _ => 0,
        })
        .max()
        .unwrap_or(0)
}

impl Emitter {
    /// `eq`'s operands have one type: when either is a scalar word, both are, and equal words
    /// mean equal values (P1 F3).
    fn scalar_eq(&self, fid: FunId, args: &[Var]) -> bool {
        args.iter().any(|&a| self.sc.get(fid, a))
    }

    /// Whether `st` is emitted as an invoke: `may_unwind`, except an `eq` that is an `icmp`.
    fn invokes(&self, fid: FunId, st: &Stmt) -> bool {
        match st {
            Stmt::Let(
                _,
                Op::Prim {
                    prim: Prim::Eq,
                    args,
                    ..
                },
            ) if self.scalar_eq(fid, args) => false,
            _ => may_unwind(st),
        }
    }

    fn t(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }

    fn args(vs: &[Var]) -> String {
        vs.iter()
            .map(|v| format!("i64 %v{v}"))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn fun(&mut self, id: FunId, f: &Fun) -> Result<(), String> {
        self.pads.clear(); // a function that failed to emit may have left some behind
        let live = liveness(f);
        // Invokes split blocks: a phi names the part its predecessor's terminator ends up in.
        let end: Vec<String> = f
            .blocks
            .iter()
            .enumerate()
            .map(
                |(bi, b)| match b.stmts.iter().rposition(|st| self.invokes(id, st)) {
                    Some(j) => format!("b{bi}_{j}"),
                    None => format!("b{bi}"),
                },
            )
            .collect();
        let pers = if f
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|st| self.invokes(id, st))
        {
            " personality ptr @__gcc_personality_v0"
        } else {
            ""
        };
        let _ = writeln!(
            self.out,
            "define internal tailcc i64 @f{id}({}) #0{pers} {{",
            Self::args(&f.params)
        );
        let mut incoming: HashMap<BlockId, Vec<(usize, &[Var])>> = HashMap::new();
        for (bi, b) in f.blocks.iter().enumerate() {
            if let Term::Jump { target, args } = &b.term {
                incoming.entry(*target).or_default().push((bi, args));
            }
        }
        let mut unreachable = false;
        let hargs = hargs_len(f);
        for (bi, b) in f.blocks.iter().enumerate() {
            let _ = writeln!(self.out, "b{bi}:");
            for (k, param) in b.params.iter().enumerate() {
                match incoming.get(&(bi as BlockId)) {
                    Some(ins) => {
                        let ins: Vec<String> = ins
                            .iter()
                            .map(|(pred, args)| format!("[ %v{}, %{} ]", args[k], end[*pred]))
                            .collect();
                        let _ = writeln!(self.out, "  %v{param} = phi i64 {}", ins.join(", "));
                    }
                    // A block nothing jumps to: its parameters are never read.
                    None => {
                        let _ = writeln!(self.out, "  %v{param} = add i64 0, 0");
                    }
                }
            }
            if bi == 0 && hargs > 0 {
                let _ = writeln!(self.out, "  %hargs = alloca [{hargs} x i64], align 8");
            }
            for (j, st) in b.stmts.iter().enumerate() {
                let site = self.invokes(id, st).then_some(Site { block: bi, stmt: j });
                if let Some(s) = &site {
                    // P1 F4: a scalar needs no release when unwinding.
                    let owned: Vec<Var> = owned_at(f, &live, bi as BlockId, j + 1)
                        .into_iter()
                        .filter(|&v| !self.sc.get(id, v))
                        .collect();
                    self.pad(s, &owned);
                }
                self.stmt(id, st, site.as_ref())?;
            }
            unreachable |= self.term(id, &b.term);
        }
        if unreachable {
            let _ = writeln!(
                self.out,
                "unr:\n  call void @rt_unreachable(i32 {id})\n  unreachable"
            );
        }
        let pads = std::mem::take(&mut self.pads);
        self.out.push_str(&pads);
        let _ = writeln!(self.out, "}}\n");
        Ok(())
    }

    /// The cleanup pad of `s`: dec what the frame owns while paused in that call, scalars aside,
    /// then resume unwinding.
    fn pad(&mut self, s: &Site, owned: &[Var]) {
        let (b, j) = (s.block, s.stmt);
        let _ = writeln!(
            self.pads,
            "lp{b}_{j}:\n  %ex{b}_{j} = landingpad {{ ptr, i32 }}\n          cleanup"
        );
        for v in owned {
            let _ = writeln!(self.pads, "  call void @rt_dec(i64 %v{v})");
        }
        let _ = writeln!(self.pads, "  resume {{ ptr, i32 }} %ex{b}_{j}");
    }

    /// `%v{dst} = call {callee}`, or, at a site that may unwind, an invoke that continues at the
    /// site's label.
    fn call(o: &mut String, dst: Var, callee: &str, site: Option<&Site>) {
        match site {
            None => {
                let _ = writeln!(o, "  %v{dst} = call {callee}");
            }
            Some(s) => {
                let (b, j) = (s.block, s.stmt);
                let _ = writeln!(
                    o,
                    "  %v{dst} = invoke {callee}\n          to label %b{b}_{j} unwind label %lp{b}_{j}\nb{b}_{j}:"
                );
            }
        }
    }

    fn stmt(&mut self, fid: FunId, st: &Stmt, site: Option<&Site>) -> Result<(), String> {
        match st {
            // P1 F4: inc and dec are no-ops on a scalar word.
            Stmt::Inc(v) | Stmt::Dec(v) if self.sc.get(fid, *v) => {}
            Stmt::Inc(v) => {
                let _ = writeln!(self.out, "  call void @rt_inc(i64 %v{v})");
            }
            Stmt::Dec(v) => {
                let _ = writeln!(self.out, "  call void @rt_dec(i64 %v{v})");
            }
            Stmt::Let(v, op) => self.op(fid, *v, op, site)?,
        }
        Ok(())
    }

    fn op(&mut self, fid: FunId, v: Var, op: &Op, site: Option<&Site>) -> Result<(), String> {
        let o = &mut String::new();
        match op {
            Op::Const(c) => match (const_word(c), c) {
                (Some(w), _) => {
                    let _ = writeln!(o, "  %v{v} = add i64 0, {w}");
                }
                (None, Const::Str(s)) => {
                    self.strings.push(s.as_bytes().to_vec());
                    let k = self.strings.len() - 1;
                    let _ = writeln!(
                        o,
                        "  %v{v} = call i64 @rt_str_lit(i32 {fid}, ptr @s{k}, i64 {})",
                        s.len()
                    );
                }
                (None, Const::Bytes(b)) => {
                    self.strings.push(b.clone());
                    let k = self.strings.len() - 1;
                    let _ = writeln!(
                        o,
                        "  %v{v} = call i64 @rt_bytes_lit(i32 {fid}, ptr @s{k}, i64 {})",
                        b.len()
                    );
                }
                (None, Const::Float(x)) => {
                    let _ = writeln!(
                        o,
                        "  %v{v} = call i64 @rt_float(i32 {fid}, double 0x{:016X})",
                        x.to_bits()
                    );
                }
                (None, _) => unreachable!("const_word covers immediates"),
            },
            Op::Alloc { ctor, fields } => {
                // The runtime stores a constructor's arity in 16 bits.
                if fields.len() > u16::MAX as usize {
                    return Err(format!(
                        "a constructor with {} fields exceeds the runtime's limit of {}",
                        fields.len(),
                        u16::MAX
                    ));
                }
                let _ = writeln!(
                    o,
                    "  %v{v} = call i64 @rt_alloc_ctor(i32 {fid}, i32 {ctor}, i64 {})",
                    fields.len()
                );
                for (i, f) in fields.iter().enumerate() {
                    let _ = writeln!(
                        o,
                        "  call void @rt_init_field(i64 %v{v}, i64 {i}, i64 %v{f})"
                    );
                }
            }
            Op::Field { obj, index } => {
                let _ = writeln!(
                    o,
                    "  %v{v} = call i64 @rt_field(i32 {fid}, i64 %v{obj}, i64 {index})"
                );
            }
            Op::Call { fun, args } => {
                let callee = format!("tailcc i64 @f{fun}({})", Self::args(args));
                Self::call(o, v, &callee, site);
            }
            Op::CallClosure { clo, arg } => {
                let fp = self.t();
                let _ = writeln!(
                    o,
                    "  {fp} = call ptr @rt_closure_fn(i32 {fid}, i64 %v{clo})"
                );
                let callee = format!("tailcc i64 {fp}(i64 %v{clo}, i64 %v{arg})");
                Self::call(o, v, &callee, site);
            }
            Op::MakeClosure { fun, captured } => {
                if captured.len() > u16::MAX as usize {
                    return Err("a closure captures too many variables".into());
                }
                let _ = writeln!(
                    o,
                    "  %v{v} = call i64 @rt_alloc_closure(i32 {fid}, ptr @f{fun}, i64 {})",
                    captured.len()
                );
                for (i, c) in captured.iter().enumerate() {
                    let _ = writeln!(
                        o,
                        "  call void @rt_init_capture(i64 %v{v}, i64 {i}, i64 %v{c})"
                    );
                }
            }
            // The accessor takes the caller's id: a cyclic initialization blames the referencing code.
            Op::Global(g) => {
                Self::call(o, v, &format!("tailcc i64 @global{g}(i32 {fid})"), site);
            }
            Op::Code { .. } => return Err("quoted code cannot run in a native binary".into()),
            // V7 (H34): the clauses (or arguments) go by memory; the runtime copies them.
            Op::Handle {
                effect,
                body,
                clauses,
                ret,
            } => {
                let cl = self.hargs(o, clauses);
                let r = ret.map_or("0".to_string(), |r| format!("%v{r}"));
                let callee = format!(
                    "tailcc i64 @alang_handle(i32 {fid}, i64 {effect}, i64 %v{body}, {cl}, i64 {}, i64 {r})",
                    clauses.len()
                );
                Self::call(o, v, &callee, site);
            }
            Op::Perform {
                effect,
                index,
                args,
            } => {
                let a = self.hargs(o, args);
                let callee = format!(
                    "i64 @rt_perform(i32 {fid}, i64 {effect}, i64 {index}, i64 {}, {a})",
                    args.len()
                );
                Self::call(o, v, &callee, site);
            }
            Op::Prim {
                prim: Prim::Hole, ..
            } => return Err(
                "a typed hole reached native code generation; build.has_holes should have refused it"
                    .into(),
            ),
            Op::Prim { prim, args, elem } => {
                if let Some(ir) = self.inline_prim(fid, v, *prim, args, *elem, site) {
                    o.push_str(&ir);
                } else {
                    let a = Self::args(args);
                    let sep = if a.is_empty() { "" } else { ", " };
                    let callee = format!("i64 @{}(i32 {fid}{sep}{a})", prim_symbol(*prim));
                    Self::call(o, v, &callee, site);
                }
            }
        }
        self.out.push_str(o);
        Ok(())
    }

    /// An Int or Bool primitive as IR on the tagged words (P1 F3), or `None` when it stays a
    /// runtime call. No tag is checked: the builtins' types (`+` is `(-> Int Int Int)`, `not` is
    /// `(-> Bool Bool)`) make the type checker guarantee the operands. Each result is
    /// bit-identical to runtime.c's: an Int is `n<<1|1`, so `a+b-1` is `(x+y)<<1|1` with the
    /// 64-bit wrap `mk_int` has, and `2x+1 < 2y+1` exactly when `x < y`.
    ///
    /// Inlining drops runtime.c's INTERNAL "expected an Int" check (`want_int`): a lowering bug
    /// that hands one of these an ill-typed word now yields a garbage word, not a diagnostic.
    ///
    /// P2: `array-length`, `array-get` and `array-set!` of a scalar value are inline too (only the
    /// bounds check stays, failing through rt_array_oob). Like the scalar prims they rely on
    /// typing: they drop runtime.c's `want_arr` check on the array and `want_int` on the index,
    /// so an ill-typed word there is read as an array or an index unchecked.
    ///
    /// P3: `elem` is the site's static element type. A known one (`Bool`, `Char`, `Imm`, `Word`)
    /// emits only the live layout, with no layout-flag load or branch; `Any` switches three ways
    /// on the flag (P4: words, bits, 32-bit code points).
    fn inline_prim(
        &mut self,
        fid: FunId,
        v: Var,
        prim: Prim,
        args: &[Var],
        elem: Elem,
        site: Option<&Site>,
    ) -> Option<String> {
        let mut o = String::new();
        let a = |k: usize| format!("%v{}", args[k]);
        let (tw, fw) = (bool_word(true), bool_word(false));
        match prim {
            Prim::Add => {
                let s = self.t();
                let _ = writeln!(
                    o,
                    "  {s} = add i64 {}, {}\n  %v{v} = sub i64 {s}, 1",
                    a(0),
                    a(1)
                );
            }
            Prim::Sub => {
                let s = self.t();
                let _ = writeln!(
                    o,
                    "  {s} = sub i64 {}, {}\n  %v{v} = add i64 {s}, 1",
                    a(0),
                    a(1)
                );
            }
            // x * 2y = 2xy, then the tag bit.
            Prim::Mul => {
                let (x, y, m) = (self.t(), self.t(), self.t());
                let _ = writeln!(
                    o,
                    "  {x} = ashr i64 {}, 1\n  {y} = sub i64 {}, 1\n  {m} = mul i64 {x}, {y}\n  %v{v} = or i64 {m}, 1",
                    a(0),
                    a(1)
                );
            }
            Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge => {
                let pred = match prim {
                    Prim::Lt => "slt",
                    Prim::Le => "sle",
                    Prim::Gt => "sgt",
                    _ => "sge",
                };
                let c = self.t();
                let _ = writeln!(
                    o,
                    "  {c} = icmp {pred} i64 {}, {}\n  %v{v} = select i1 {c}, i64 {tw}, i64 {fw}",
                    a(0),
                    a(1)
                );
            }
            Prim::Not => {
                let _ = writeln!(o, "  %v{v} = xor i64 {}, {}", a(0), tw ^ fw);
            }
            Prim::Eq if self.scalar_eq(fid, args) => {
                let c = self.t();
                let _ = writeln!(
                    o,
                    "  {c} = icmp eq i64 {}, {}\n  %v{v} = select i1 {c}, i64 {tw}, i64 {fw}",
                    a(0),
                    a(1)
                );
            }
            Prim::Div | Prim::Rem => {
                let s = site.expect("`/` and `%` may unwind, so they always have a site");
                self.div_rem(&mut o, fid, v, prim, args, s);
            }
            // P2: runtime.c's Arr: `len` at +8.
            Prim::ArrayLength => {
                let (p, lp, len, sh) = (self.t(), self.t(), self.t(), self.t());
                let _ = writeln!(
                    o,
                    "  {p} = inttoptr i64 {} to ptr\n  {lp} = getelementptr inbounds i8, ptr {p}, i64 8\n  \
                     {len} = load i64, ptr {lp}, align 8\n  {sh} = shl i64 {len}, 1\n  %v{v} = or i64 {sh}, 1",
                    a(0)
                );
            }
            Prim::ArrayGet => {
                let s = site.expect("array-get may unwind, so it always has a site");
                self.array_get(&mut o, fid, v, args, elem, s);
            }
            // P1 F6: a scalar value means scalar elements, so neither it nor the old one is
            // counted. Any other value keeps the call, which counts and handles all three layouts.
            // P3: so does a Bool, Char or Imm site, whatever the scalars pass knows of the value.
            Prim::ArraySet
                if matches!(elem, Elem::Bool | Elem::Char | Elem::Imm)
                    || self.sc.get(fid, args[1]) =>
            {
                let s = site.expect("array-set! may unwind, so it always has a site");
                self.array_set_scalar(&mut o, fid, v, args, elem, s);
            }
            _ => return None,
        }
        Some(o)
    }

    /// `/` or `%` (P1 F3): `sdiv`/`srem` on the untagged values, retagged. A zero divisor takes
    /// the runtime call, which raises `eval.div_by_zero` with its message through the site's
    /// landing pad and never returns. The fast path continues at the site's label
    /// (`b{block}_{stmt}`), which the phis after it name. `-2^62 / -1` is 2^62, which fits in i64
    /// and wraps when retagged, as runtime.c's `mk_int` does.
    fn div_rem(&mut self, o: &mut String, fid: FunId, v: Var, prim: Prim, args: &[Var], s: &Site) {
        let (a, b) = (format!("%v{}", args[0]), format!("%v{}", args[1]));
        let (x, y, z, r, q, sh) = (self.t(), self.t(), self.t(), self.t(), self.t(), self.t());
        let (op, sym) = if prim == Prim::Div {
            ("sdiv", "rt_p_div")
        } else {
            ("srem", "rt_p_rem")
        };
        let n = self.tmp; // unique in the module: names this site's extra blocks
        let fast = format!("b{}_{}", s.block, s.stmt);
        let _ = writeln!(
            o,
            "  {x} = ashr i64 {a}, 1\n  {y} = ashr i64 {b}, 1\n  {z} = icmp eq i64 {y}, 0\n  \
             br i1 {z}, label %dz{n}, label %{fast}\ndz{n}:"
        );
        let callee = format!("i64 @{sym}(i32 {fid}, i64 {a}, i64 {b})");
        let _ = writeln!(
            o,
            "  {r} = invoke {callee}\n          to label %dzu{n} unwind label %lp{}_{}\ndzu{n}:\n  unreachable",
            s.block, s.stmt
        );
        let _ = writeln!(
            o,
            "{fast}:\n  {q} = {op} i64 {x}, {y}\n  {sh} = shl i64 {q}, 1\n  %v{v} = or i64 {sh}, 1"
        );
    }

    /// P2: the start of an inline `array-get`/`array-set!` on index `i` and array `arr`: untag
    /// the index, load `len` (runtime.c's Arr: `len` at +8), and one unsigned compare, which
    /// also catches a negative index. A failure goes to rt_array_oob, which raises
    /// `eval.index_out_of_bounds` with its message through the site's landing pad and never
    /// returns. Then it loads `buf` (+24) and, for `Elem::Any`, switches on the layout (the u16
    /// at +6: 0 words, 1 bits, 2 32-bit code points) to `awd{n}` (words, the default and the
    /// likely arm), `apk{n}` (bits) or `au4{n}` (P4: code points); the caller continues in
    /// `apk{n}`, and must then write the `awd{n}` and `au4{n}` blocks after it (each path ending
    /// in a branch to the site's label). P3: a known `elem` has one layout, so there is no flag load or branch and the
    /// caller's body follows `ain{n}` straight-line. Returns `(n, index, buf)`.
    fn array_access(
        &mut self,
        o: &mut String,
        fid: FunId,
        i: Var,
        arr: Var,
        elem: Elem,
        s: &Site,
    ) -> (usize, String, String) {
        let (ix, p, lp, len, ok) = (self.t(), self.t(), self.t(), self.t(), self.t());
        let (bp, buf) = (self.t(), self.t());
        let n = self.tmp; // unique in the module: names this site's extra blocks
        let _ = writeln!(
            o,
            "  {ix} = ashr i64 %v{i}, 1\n  {p} = inttoptr i64 %v{arr} to ptr\n  \
             {lp} = getelementptr inbounds i8, ptr {p}, i64 8\n  {len} = load i64, ptr {lp}, align 8\n  \
             {ok} = icmp ult i64 {ix}, {len}\n  br i1 {ok}, label %ain{n}, label %aob{n}, !prof !0\naob{n}:"
        );
        let _ = writeln!(
            o,
            "  invoke void @rt_array_oob(i32 {fid}, i64 {ix}, i64 {len})\n          \
             to label %aobu{n} unwind label %lp{}_{}\naobu{n}:\n  unreachable\nain{n}:",
            s.block, s.stmt
        );
        let _ = writeln!(
            o,
            "  {bp} = getelementptr inbounds i8, ptr {p}, i64 24\n  {buf} = load ptr, ptr {bp}, align 8"
        );
        if elem == Elem::Any {
            let (fp, fl) = (self.t(), self.t());
            let _ = writeln!(
                o,
                "  {fp} = getelementptr inbounds i8, ptr {p}, i64 6\n  {fl} = load i16, ptr {fp}, align 2\n  \
                 switch i16 {fl}, label %awd{n} [ i16 1, label %apk{n}\n    i16 2, label %au4{n} ], !prof !1\napk{n}:"
            );
        }
        (n, ix, buf)
    }

    /// The byte of bit `ix` in a packed `buf`, and the bit's shift within it, as an i8.
    fn packed_byte(&mut self, o: &mut String, ix: &str, buf: &str) -> (String, String, String) {
        let (by, bp, b, sh, sh8) = (self.t(), self.t(), self.t(), self.t(), self.t());
        let _ = writeln!(
            o,
            "  {by} = lshr i64 {ix}, 3\n  {bp} = getelementptr inbounds i8, ptr {buf}, i64 {by}\n  \
             {b} = load i8, ptr {bp}, align 1\n  {sh} = and i64 {ix}, 7\n  {sh8} = trunc i64 {sh} to i8"
        );
        (bp, b, sh8)
    }

    /// P2: `array-get` inline. Packed: the bit as a Bool word (`bit << 5 | 6`, runtime.c's
    /// `mk_bool`). Words: the word, counted (rt_inc is a no-op on a scalar word; it is skipped
    /// when the scalars pass knows the result is one). Only bits below `len` are read: the rest
    /// of the last byte is unspecified. Ends at the site's label, which the phis after it name.
    ///
    /// P3: a `Bool` site emits only the packed path and an `Imm`/`Word` site only the word path,
    /// defining the result directly (no phi); an `Imm` element is never counted. P4: an `Any`
    /// site has a third path, `au4{n}`, reading a code point; a `Char` site emits only that one
    /// (never counted).
    fn array_get(
        &mut self,
        o: &mut String,
        fid: FunId,
        v: Var,
        args: &[Var],
        elem: Elem,
        s: &Site,
    ) {
        let (n, ix, buf) = self.array_access(o, fid, args[0], args[1], elem, s);
        let fast = format!("b{}_{}", s.block, s.stmt);
        let dst = format!("%v{v}");
        // A `Char` or `Imm` element is scalar by its type: this holds without the scalars pass.
        let counted = !matches!(elem, Elem::Char | Elem::Imm) && !self.sc.get(fid, v);
        match elem {
            Elem::Any => {
                let (wp, ww, wu) = (self.t(), self.t(), self.t());
                self.get_packed(o, &ix, &buf, &wp);
                let _ = writeln!(o, "  br label %{fast}\nawd{n}:");
                self.get_word(o, &ix, &buf, &ww, counted);
                let _ = writeln!(o, "  br label %{fast}\nau4{n}:");
                self.get_u32(o, &ix, &buf, &wu);
                let _ = writeln!(
                    o,
                    "  br label %{fast}\n{fast}:\n  \
                     {dst} = phi i64 [ {wp}, %apk{n} ], [ {ww}, %awd{n} ], [ {wu}, %au4{n} ]"
                );
            }
            Elem::Bool => {
                self.get_packed(o, &ix, &buf, &dst);
                let _ = writeln!(o, "  br label %{fast}\n{fast}:");
            }
            Elem::Char => {
                self.get_u32(o, &ix, &buf, &dst);
                let _ = writeln!(o, "  br label %{fast}\n{fast}:");
            }
            Elem::Imm | Elem::Word => {
                self.get_word(o, &ix, &buf, &dst, counted);
                let _ = writeln!(o, "  br label %{fast}\n{fast}:");
            }
        }
    }

    /// P4: the packed-Char `array-get` body: the code point at `ix` of `buf` as a Char word
    /// (`cp << 5 | tag`, runtime.c's `mk_char`), into `dst`. Never counted.
    fn get_u32(&mut self, o: &mut String, ix: &str, buf: &str, dst: &str) {
        let (ep, u, z, sh) = (self.t(), self.t(), self.t(), self.t());
        let tag = const_word(&Const::Char('\0')).expect("a Char is immediate");
        let _ = writeln!(
            o,
            "  {ep} = getelementptr inbounds i32, ptr {buf}, i64 {ix}\n  {u} = load i32, ptr {ep}, align 4\n  \
             {z} = zext i32 {u} to i64\n  {sh} = shl i64 {z}, 5\n  {dst} = or i64 {sh}, {tag}"
        );
    }

    /// P4: the packed-Char `array-set!` body: Char word `x`'s code point (`x >> 5`) into `ix` of
    /// `buf`.
    fn set_u32(&mut self, o: &mut String, ix: &str, buf: &str, x: &str) {
        let (p, t, ep) = (self.t(), self.t(), self.t());
        let _ = writeln!(
            o,
            "  {p} = lshr i64 {x}, 5\n  {t} = trunc i64 {p} to i32\n  \
             {ep} = getelementptr inbounds i32, ptr {buf}, i64 {ix}\n  store i32 {t}, ptr {ep}, align 4"
        );
    }

    /// The packed `array-get` body: bit `ix` of `buf` as a Bool word, into `dst`.
    fn get_packed(&mut self, o: &mut String, ix: &str, buf: &str, dst: &str) {
        let (_, b, sh8) = self.packed_byte(o, ix, buf);
        let (bb, bit, bz, w1) = (self.t(), self.t(), self.t(), self.t());
        let _ = writeln!(
            o,
            "  {bb} = lshr i8 {b}, {sh8}\n  {bit} = and i8 {bb}, 1\n  {bz} = zext i8 {bit} to i64\n  \
             {w1} = shl i64 {bz}, 5\n  {dst} = or i64 {w1}, {}",
            bool_word(false)
        );
    }

    /// The word `array-get` body: word `ix` of `buf` into `dst`, counted when `counted`.
    fn get_word(&mut self, o: &mut String, ix: &str, buf: &str, dst: &str, counted: bool) {
        let ep = self.t();
        let _ = writeln!(
            o,
            "  {ep} = getelementptr inbounds i64, ptr {buf}, i64 {ix}\n  {dst} = load i64, ptr {ep}, align 8"
        );
        if counted {
            let _ = writeln!(o, "  call void @rt_inc(i64 {dst})");
        }
    }

    /// P2: `array-set!` of a scalar (known by the scalars pass, or by a Bool/Char/Imm element type)
    /// inline. Packed: rewrite the element's bit of its byte with the value's payload bit
    /// (`v >> 5 & 1`). Words: a plain store (P1 F6: nothing to count). P4: 32-bit code points:
    /// a `store i32` of the Char's payload (`v >> 5`). Yields `unit`.
    ///
    /// P3: a `Bool` site emits only the packed path; an `Imm` site, or a `Word` site whose value
    /// the scalars pass knows is scalar, only the word store. P4: an `Any` site also has the
    /// `au4{n}` path storing a code point; a `Char` site emits only that one.
    fn array_set_scalar(
        &mut self,
        o: &mut String,
        fid: FunId,
        v: Var,
        args: &[Var],
        elem: Elem,
        s: &Site,
    ) {
        let (n, ix, buf) = self.array_access(o, fid, args[0], args[2], elem, s);
        let x = format!("%v{}", args[1]);
        let fast = format!("b{}_{}", s.block, s.stmt);
        match elem {
            Elem::Any => {
                self.set_packed(o, &ix, &buf, &x);
                let _ = writeln!(o, "  br label %{fast}\nawd{n}:");
                self.set_word(o, &ix, &buf, &x);
                let _ = writeln!(o, "  br label %{fast}\nau4{n}:");
                self.set_u32(o, &ix, &buf, &x);
            }
            Elem::Bool => self.set_packed(o, &ix, &buf, &x),
            Elem::Char => self.set_u32(o, &ix, &buf, &x),
            Elem::Imm | Elem::Word => self.set_word(o, &ix, &buf, &x),
        }
        let _ = writeln!(
            o,
            "  br label %{fast}\n{fast}:\n  %v{v} = add i64 0, {}",
            const_word(&Const::Unit).expect("unit is immediate")
        );
    }

    /// The packed `array-set!` body: bit `ix` of `buf` becomes Bool word `x`'s payload bit.
    fn set_packed(&mut self, o: &mut String, ix: &str, buf: &str, x: &str) {
        let (bp, b, sh8) = self.packed_byte(o, ix, buf);
        let (m, nm, cl, vb, vb1, vb8, vs, nb) = (
            self.t(),
            self.t(),
            self.t(),
            self.t(),
            self.t(),
            self.t(),
            self.t(),
            self.t(),
        );
        let _ = writeln!(
            o,
            "  {m} = shl i8 1, {sh8}\n  {nm} = xor i8 {m}, -1\n  {cl} = and i8 {b}, {nm}\n  \
             {vb} = lshr i64 {x}, 5\n  {vb1} = and i64 {vb}, 1\n  {vb8} = trunc i64 {vb1} to i8\n  \
             {vs} = shl i8 {vb8}, {sh8}\n  {nb} = or i8 {cl}, {vs}\n  store i8 {nb}, ptr {bp}, align 1"
        );
    }

    /// The word `array-set!` body: a plain store of `x` into word `ix` of `buf`.
    fn set_word(&mut self, o: &mut String, ix: &str, buf: &str, x: &str) {
        let ep = self.t();
        let _ = writeln!(
            o,
            "  {ep} = getelementptr inbounds i64, ptr {buf}, i64 {ix}\n  store i64 {x}, ptr {ep}, align 8"
        );
    }

    /// Stores `vs` into `%hargs` and returns the pointer operand (`ptr null` when empty).
    fn hargs(&mut self, o: &mut String, vs: &[Var]) -> String {
        if vs.is_empty() {
            return "ptr null".into();
        }
        for (i, x) in vs.iter().enumerate() {
            let p = self.t();
            let _ = writeln!(
                o,
                "  {p} = getelementptr inbounds i64, ptr %hargs, i64 {i}\n  store i64 %v{x}, ptr {p}"
            );
        }
        "ptr %hargs".into()
    }

    /// Emits a terminator; returns whether it needs the shared `unr` block.
    fn term(&mut self, fid: FunId, t: &Term) -> bool {
        match t {
            Term::Ret(x) => {
                let _ = writeln!(self.out, "  ret i64 %v{x}");
            }
            Term::TailCall { fun, args } => {
                let r = self.t();
                let _ = writeln!(
                    self.out,
                    "  {r} = tail call tailcc i64 @f{fun}({})\n  ret i64 {r}",
                    Self::args(args)
                );
            }
            Term::TailCallClosure { clo, arg } => {
                let (fp, r) = (self.t(), self.t());
                let _ = writeln!(
                    self.out,
                    "  {fp} = call ptr @rt_closure_fn(i32 {fid}, i64 %v{clo})"
                );
                let _ = writeln!(
                    self.out,
                    "  {r} = tail call tailcc i64 {fp}(i64 %v{clo}, i64 %v{arg})\n  ret i64 {r}"
                );
            }
            Term::SwitchTag {
                scrut,
                arms,
                default,
            } => {
                let tg = self.t();
                let _ = writeln!(
                    self.out,
                    "  {tg} = call i64 @rt_ctor_tag(i32 {fid}, i64 %v{scrut})"
                );
                let d = default.map_or("unr".to_string(), |b| format!("b{b}"));
                let arms: Vec<String> = arms
                    .iter()
                    .map(|(id, b)| format!("i64 {id}, label %b{b}"))
                    .collect();
                let _ = writeln!(
                    self.out,
                    "  switch i64 {tg}, label %{d} [ {} ]",
                    arms.join(" ")
                );
                return default.is_none();
            }
            Term::SwitchInt {
                scrut,
                arms,
                default,
            } => {
                // rt_payload, inline (P1 F3): an Int's value, else a Char's or Bool's payload.
                let (lo, int, ip, op, p) = (self.t(), self.t(), self.t(), self.t(), self.t());
                let _ = writeln!(
                    self.out,
                    "  {lo} = and i64 %v{scrut}, 1\n  {int} = icmp ne i64 {lo}, 0\n  \
                     {ip} = ashr i64 %v{scrut}, 1\n  {op} = lshr i64 %v{scrut}, 5\n  \
                     {p} = select i1 {int}, i64 {ip}, i64 {op}"
                );
                let arms: Vec<String> = arms
                    .iter()
                    .map(|(n, b)| format!("i64 {n}, label %b{b}"))
                    .collect();
                let _ = writeln!(
                    self.out,
                    "  switch i64 {p}, label %b{default} [ {} ]",
                    arms.join(" ")
                );
            }
            Term::Jump { target, .. } => {
                let _ = writeln!(self.out, "  br label %b{target}");
            }
            Term::Unreachable => {
                let _ = writeln!(
                    self.out,
                    "  call void @rt_unreachable(i32 {fid})\n  unreachable"
                );
            }
        }
        false
    }

    /// `@global{i}(i32 %fid)` returns the global's value, computing it once on first use (spec
    /// §5.4). `@gs{i}` is 0 (not computed), 1 (done), 2 (done, holding a Ref or Array: main task
    /// only, A7) or a pointer to the runtime's record of the initialization in progress. `%fid`
    /// is the caller, blamed for `eval.cyclic_init`.
    fn global(&mut self, i: usize, g: &Global) {
        let init = g.init;
        let _ = writeln!(
            self.out,
            "@g{i} = internal global i64 0\n@gs{i} = internal global i64 0\n\
             @gn{i} = private unnamed_addr constant [{n} x i8] c\"{name}\\00\"\n\
             define internal i64 @ginit{i}() #0 {{\n  %r = call tailcc i64 @f{init}()\n  ret i64 %r\n}}\n\
             define internal tailcc i64 @global{i}(i32 %fid) #0 {{\n\
             entry:\n  %s = load atomic i64, ptr @gs{i} acquire, align 8\n  %d = icmp eq i64 %s, 1\n\
             \x20 br i1 %d, label %done, label %slow\n\
             done:\n  %v = load i64, ptr @g{i}\n  call void @rt_inc(i64 %v)\n  ret i64 %v\n\
             slow:\n  %r = call i64 @rt_global(i32 %fid, ptr @gs{i}, ptr @g{i}, ptr @ginit{i}, ptr @gn{i})\n  ret i64 %r\n}}\n",
            n = g.name.len() + 1,
            name = c_string(g.name.as_bytes()),
        );
    }

    fn finish(mut self, p: &Program) -> String {
        let mut m = String::from("; alang native module\n\n");
        for (k, s) in self.strings.iter().enumerate() {
            let _ = writeln!(
                m,
                "@s{k} = private unnamed_addr constant [{} x i8] c\"{}\"",
                s.len(),
                c_string(s)
            );
        }
        let table = |m: &mut String, name: &str, prefix: &str, items: Vec<String>| {
            for (i, it) in items.iter().enumerate() {
                let _ = writeln!(
                    m,
                    "@{prefix}{i} = private unnamed_addr constant [{} x i8] c\"{}\\00\"",
                    it.len() + 1,
                    c_string(it.as_bytes())
                );
            }
            let refs: Vec<String> = (0..items.len())
                .map(|i| format!("ptr @{prefix}{i}"))
                .collect();
            let _ = writeln!(
                m,
                "@{name} = constant [{} x ptr] {}",
                items.len(),
                init(&refs)
            );
        };
        table(
            &mut m,
            "alang_ctor_names",
            "cn",
            p.ctors.iter().map(|c| c.name.clone()).collect(),
        );
        let ar: Vec<String> = p.ctors.iter().map(|c| format!("i32 {}", c.arity)).collect();
        let _ = writeln!(
            m,
            "@alang_ctor_arity = constant [{} x i32] {}",
            ar.len(),
            init(&ar)
        );
        let _ = writeln!(m, "@alang_ctor_count = constant i64 {}", p.ctors.len());
        // Canonical-via (L1 A6): each constructor's canonical function, a C-callable wrapper
        // (or null), and for `show` the relative name of its type's generate-via function (A7).
        let canon_of = |i: usize| p.ctor_canon.get(i).copied().flatten().map(|k| k as usize);
        let canon: Vec<String> = (0..p.ctors.len())
            .map(|i| match canon_of(i) {
                Some(k) => format!("ptr @alang_canon{}", p.canon[k].fun),
                None => "ptr null".into(),
            })
            .collect();
        let _ = writeln!(
            m,
            "@alang_ctor_canon = constant [{} x ptr] {}",
            canon.len(),
            init(&canon)
        );
        for (k, c) in p.canon.iter().enumerate() {
            if let Some(v) = &c.via {
                let _ = writeln!(
                    m,
                    "@cv{k} = private unnamed_addr constant [{} x i8] c\"{}\\00\"",
                    v.len() + 1,
                    c_string(v.as_bytes())
                );
            }
        }
        let via: Vec<String> = (0..p.ctors.len())
            .map(|i| match canon_of(i) {
                Some(k) if p.canon[k].via.is_some() => format!("ptr @cv{k}"),
                _ => "ptr null".into(),
            })
            .collect();
        let _ = writeln!(
            m,
            "@alang_ctor_via = constant [{} x ptr] {}\n@alang_canon_count = constant i64 {}",
            via.len(),
            init(&via),
            p.canon.len()
        );
        let pre: Vec<String> = p.prelude.iter().map(|i| format!("i32 {i}")).collect();
        let _ = writeln!(
            m,
            "@alang_prelude_ctors = constant [{} x i32] {}",
            pre.len(),
            init(&pre)
        );
        table(
            &mut m,
            "alang_fun_defs",
            "fd",
            p.funs.iter().map(|f| f.def.clone()).collect(),
        );
        let _ = writeln!(m, "@alang_fun_count = constant i64 {}", p.funs.len());
        // User effects' names and their operations' names, for the unhandled-effect backstop.
        table(
            &mut m,
            "alang_effect_names",
            "en",
            p.effects.iter().map(|e| e.name.clone()).collect(),
        );
        for (i, e) in p.effects.iter().enumerate() {
            table(
                &mut m,
                &format!("alang_effect_ops{i}"),
                &format!("eo{i}_"),
                e.ops.iter().map(|(n, _)| n.clone()).collect(),
            );
        }
        let eo: Vec<String> = (0..p.effects.len())
            .map(|i| format!("ptr @alang_effect_ops{i}"))
            .collect();
        let _ = writeln!(
            m,
            "@alang_effect_ops = constant [{} x ptr] {}\n@alang_effect_count = constant i64 {}",
            eo.len(),
            init(&eo),
            p.effects.len()
        );
        let gv: Vec<String> = (0..p.globals.len()).map(|i| format!("ptr @g{i}")).collect();
        let gs: Vec<String> = (0..p.globals.len())
            .map(|i| format!("ptr @gs{i}"))
            .collect();
        let _ = writeln!(
            m,
            "@alang_global_vals = constant [{} x ptr] {}",
            gv.len(),
            init(&gv)
        );
        let _ = writeln!(
            m,
            "@alang_global_states = constant [{} x ptr] {}",
            gs.len(),
            init(&gs)
        );
        let _ = writeln!(
            m,
            "@alang_global_count = constant i64 {}\n",
            p.globals.len()
        );
        m.push_str(&std::mem::take(&mut self.out));
        let _ = writeln!(
            m,
            "define i64 @alang_entry() #0 {{\n  %r = call tailcc i64 @f{}()\n  ret i64 %r\n}}\n",
            p.entry
        );
        // The runtime calls closures (spawned thunks, scope bodies, mutex callbacks) through this
        // C-callable wrapper, since C cannot use tailcc. It consumes `c` and `a`, like CallClosure.
        m.push_str(
            "define i64 @alang_apply(i64 %c, i64 %a) #0 {\n  %f = call ptr @rt_closure_fn(i32 -1, i64 %c)\n  \
             %r = call tailcc i64 %f(i64 %c, i64 %a)\n  ret i64 %r\n}\n\n",
        );
        // The same for a primitive's callback (scope bodies, mutex callbacks): a continuation
        // called there is blamed on the primitive's caller.
        m.push_str(
            "define i64 @alang_apply_at(i32 %fid, i64 %c, i64 %a) #0 {\n  %f = call ptr @rt_closure_fn(i32 %fid, i64 %c)\n  \
             %r = call tailcc i64 %f(i64 %c, i64 %a)\n  ret i64 %r\n}\n\n",
        );
        // The C walks call canonical functions through these wrappers, since C cannot use tailcc.
        let funs: std::collections::BTreeSet<FunId> = p.canon.iter().map(|c| c.fun).collect();
        for f in funs {
            let _ = writeln!(
                m,
                "define i64 @alang_canon{f}(i64 %v) #0 {{\n  %r = call tailcc i64 @f{f}(i64 %v)\n  ret i64 %r\n}}\n"
            );
        }
        m.push_str(HANDLERS);
        m.push_str(DECLS);
        for (_, prim, n) in alang_lower::PRIMS {
            let params: Vec<&str> = std::iter::repeat_n("i64", *n).collect();
            let sep = if *n == 0 { "" } else { ", " };
            let _ = writeln!(
                m,
                "declare i64 @{}(i32{sep}{})",
                prim_symbol(*prim),
                params.join(", ")
            );
        }
        // Every alang frame can be unwound through (C4: faults and cancellation unwind).
        m.push_str("\nattributes #0 = { uwtable }\n");
        // P2: an inline array bounds check almost never fails.
        m.push_str("\n!0 = !{!\"branch_weights\", i32 1048575, i32 1}\n");
        // P4: an `Elem::Any` site's layout switch favours words (the default arm).
        m.push_str("!1 = !{!\"branch_weights\", i32 2000, i32 1, i32 1}\n");
        m
    }
}

/// An array initializer; LLVM spells an empty one `zeroinitializer`.
fn init(items: &[String]) -> String {
    if items.is_empty() {
        "zeroinitializer".into()
    } else {
        format!("[{}]", items.join(", "))
    }
}

/// V7 (H34, C2): `handle` and calling a continuation enter the runtime (which switches fibers
/// and returns once the body switches back), then dispatch on what the body posted. The dispatch
/// ends in `musttail` calls of the return clause or the operation's clause, so neither leaves a
/// frame on the handler side: a clause that tail-calls its resumption runs in constant stack.
/// `@alang_resume` is what `rt_closure_fn` gives for a continuation.
const HANDLERS: &str = "define internal tailcc i64 @alang_handle(i32 %fid, i64 %effect, i64 %body, ptr %cl, i64 %n, i64 %ret) #0 {
  %h = call ptr @rt_handle_enter(i32 %fid, i64 %effect, i64 %body, ptr %cl, i64 %n, i64 %ret)
  %r = musttail call tailcc i64 @alang_dispatch(i32 %fid, ptr %h)
  ret i64 %r
}

define tailcc i64 @alang_resume(i64 %k, i64 %v) #0 {
  %h = call ptr @rt_resume_enter(i64 %k, i64 %v)
  %r = musttail call tailcc i64 @alang_dispatch(i32 -1, ptr %h)
  ret i64 %r
}

define internal tailcc i64 @alang_dispatch(i32 %fid, ptr %h) #0 {
  %s = call i64 @rt_status(ptr %h)
  switch i64 %s, label %unwound [ i64 0, label %returned i64 1, label %performed ]
returned:
  %c = call i64 @rt_take_ret(ptr %h)
  %v = call i64 @rt_take_return(ptr %h)
  %id = icmp eq i64 %c, 0
  br i1 %id, label %plain, label %clause
plain:
  ret i64 %v
clause:
  %f = call ptr @rt_closure_fn(i32 %fid, i64 %c)
  %r = musttail call tailcc i64 %f(i64 %c, i64 %v)
  ret i64 %r
performed:
  %k = call i64 @rt_take_k(ptr %h)
  %c2 = call i64 @rt_take_clause(ptr %h)
  %f2 = call ptr @rt_closure_fn(i32 %fid, i64 %c2)
  %r2 = musttail call tailcc i64 %f2(i64 %c2, i64 %k)
  ret i64 %r2
unwound:
  call void @rt_unwound(ptr %h)
  unreachable
}

";

const DECLS: &str = "declare void @rt_inc(i64)
declare void @rt_dec(i64)
declare i64 @rt_str_lit(i32, ptr, i64)
declare i64 @rt_bytes_lit(i32, ptr, i64)
declare i64 @rt_float(i32, double)
declare i64 @rt_alloc_ctor(i32, i32, i64)
declare void @rt_init_field(i64, i64, i64)
declare i64 @rt_field(i32, i64, i64)
declare i64 @rt_alloc_closure(i32, ptr, i64)
declare void @rt_init_capture(i64, i64, i64)
declare ptr @rt_closure_fn(i32, i64)
declare i64 @rt_ctor_tag(i32, i64)
declare i64 @rt_payload(i64)
declare void @rt_unreachable(i32) noreturn
declare i64 @rt_global(i32, ptr, ptr, ptr, ptr)
declare ptr @rt_handle_enter(i32, i64, i64, ptr, i64, i64)
declare ptr @rt_resume_enter(i64, i64)
declare i64 @rt_perform(i32, i64, i64, i64, ptr)
declare i64 @rt_status(ptr)
declare i64 @rt_take_ret(ptr)
declare i64 @rt_take_return(ptr)
declare i64 @rt_take_k(ptr)
declare i64 @rt_take_clause(ptr)
declare void @rt_unwound(ptr) noreturn
declare void @rt_array_oob(i32, i64, i64) noreturn
declare i32 @__gcc_personality_v0(...)
";
