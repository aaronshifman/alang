//! Model decoding: a value the solver printed (an [`Sexp`] from `get-value`) as an [`SVal`], a
//! plain tree the caller turns into an interpreter value.
//!
//! Solvers print large datatype values through nested `let` aliases (z3:
//! `(let ((a!1 (Cons 1 Nil))) (Cons 2 a!1))`, thousands of levels deep for a long list). The
//! decoder resolves aliases through an environment instead of substituting, and walks the value
//! with an explicit work stack, so nothing here recurses on the input. A decoded value nests at
//! most [`MAX_DEPTH`] constructors deep, so dropping one is safe on an ordinary 2 MiB thread.
//! Other recursive walks of a value that deep (the derived `Clone` and `PartialEq`, a
//! conversion, printing) need more in debug builds: run them on a [`crate::STACK`] thread, as
//! the prover runs everything that handles models.

use std::collections::HashMap;

use alang_store::Hash;

use crate::encode::Encoded;
use crate::mono::{MTy, Program};
use crate::sexp::{MAX_DEPTH, Sexp};

/// The most constructors one decoded value may hold. A model shares subterms through `let`
/// aliases, so a small printed model could otherwise stand for an exponentially large tree.
pub const MAX_NODES: usize = 1 << 20;

/// A decoded model value. Recursive: see the module docs on depth.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SVal {
    Int(i64),
    Bool(bool),
    Char(char),
    Unit,
    /// A constructor: its data member (group hash, index), its *declaration* index
    /// (`HData.ctors` position, A4), and its fields.
    Ctor {
        ty: (Hash, u32),
        index: u32,
        args: Vec<SVal>,
    },
}

/// A scope's bindings: few are searched, many are hashed.
enum Binds<'s> {
    Few(Vec<(&'s str, &'s Sexp)>),
    Many(HashMap<&'s str, &'s Sexp>),
}

/// Scopes with more bindings than this are hashed.
const FEW: usize = 8;

/// A scope of `let` aliases: its bindings (values are decoded in the scope they were bound in,
/// the parent, since SMT-LIB `let` binds in parallel) and the enclosing scope.
struct Scope<'s> {
    parent: Option<usize>,
    binds: Binds<'s>,
}

impl<'s> Scope<'s> {
    fn get(&self, a: &str) -> Option<&'s Sexp> {
        match &self.binds {
            // The first binding of a name wins, as in the hashed case below.
            Binds::Few(v) => v.iter().find(|(n, _)| *n == a).map(|(_, s)| *s),
            Binds::Many(m) => m.get(a).copied(),
        }
    }
}

/// The decoder's work: decode a term at a type in a scope, or build a constructor from the
/// last `arity` decoded values.
enum Task<'s> {
    Decode {
        v: &'s Sexp,
        t: MTy,
        scope: Option<usize>,
        /// Constructors enclosing this term in the value being built.
        depth: usize,
    },
    Build {
        ty: (Hash, u32),
        index: u32,
        arity: usize,
    },
}

/// `v`'s text, cut to about 80 characters for error messages.
fn short(v: &Sexp) -> String {
    const MAX: usize = 80;
    let s = v.to_string();
    match s.char_indices().nth(MAX) {
        Some((i, _)) => format!("{}…", &s[..i]),
        None => s,
    }
}

/// `t` as messages name it: `Int`, `List<Int>`.
fn ty_name(p: &Program, t: &MTy) -> String {
    match t {
        MTy::Int => "Int".into(),
        MTy::Bool => "Bool".into(),
        MTy::Char => "Char".into(),
        MTy::Unit => "Unit".into(),
        MTy::Data(d) => p
            .datas
            .get(*d)
            .map_or_else(|| format!("data instance {d}"), |x| x.display.clone()),
    }
}

/// Whether atom `a` is a literal, never an alias.
fn literal(a: &str) -> bool {
    a.starts_with('#') || a == "true" || a == "false"
}

/// A model value of type `t`. Accepts `#b…`, `#x…`, `(_ bvN W)`, `true`/`false`, `|unit|`,
/// constructor symbols and applications, `(as C S)`, and `(let ((n v)…) body)`.
/// Bit-vectors of width 63 sign-extend from bit 62; a Char must be a Unicode scalar value.
/// Fails on anything else, on a value nested deeper than [`MAX_DEPTH`] constructors, and on
/// one of more than [`MAX_NODES`] constructors.
pub fn decode(p: &Program, e: &Encoded, t: &MTy, v: &Sexp) -> Result<SVal, String> {
    let mut scopes: Vec<Scope> = Vec::new();
    let mut work = vec![Task::Decode {
        v,
        t: t.clone(),
        scope: None,
        depth: 0,
    }];
    let mut done: Vec<SVal> = Vec::new();
    let mut nodes = 0usize;
    while let Some(task) = work.pop() {
        let (mut v, t, mut scope, depth) = match task {
            Task::Build { ty, index, arity } => {
                let args = done.split_off(done.len() - arity);
                done.push(SVal::Ctor { ty, index, args });
                continue;
            }
            Task::Decode { v, t, scope, depth } => (v, t, scope, depth),
        };
        let not_a = |v: &Sexp| format!("{} is not a {}", short(v), ty_name(p, &t));
        // Look through lets and aliases to the term itself.
        loop {
            match v {
                Sexp::Atom(a) if !literal(a) => match lookup(&scopes, scope, a) {
                    Some((value, at)) => {
                        v = value;
                        scope = at;
                    }
                    None => break,
                },
                Sexp::List(items) if items.first().and_then(Sexp::atom) == Some("let") => {
                    let [_, Sexp::List(binds), body] = &items[..] else {
                        return Err(format!("a malformed let: {}", short(v)));
                    };
                    let mut pairs = Vec::with_capacity(binds.len());
                    for b in binds {
                        let Sexp::List(nv) = b else {
                            return Err(format!("a malformed let binding: {}", short(b)));
                        };
                        let [Sexp::Atom(name), value] = &nv[..] else {
                            return Err(format!("a malformed let binding: {}", short(b)));
                        };
                        pairs.push((name.as_str(), value));
                    }
                    let binds = if pairs.len() > FEW {
                        let mut m = HashMap::with_capacity(pairs.len());
                        for (n, x) in pairs {
                            m.entry(n).or_insert(x);
                        }
                        Binds::Many(m)
                    } else {
                        Binds::Few(pairs)
                    };
                    scopes.push(Scope {
                        parent: scope,
                        binds,
                    });
                    scope = Some(scopes.len() - 1);
                    v = body;
                }
                _ => break,
            }
        }
        match t {
            MTy::Int => done.push(SVal::Int(int(v).ok_or_else(|| not_a(v))?)),
            MTy::Char => {
                let n = bits(v, 21).ok_or_else(|| not_a(v))?;
                let c = u32::try_from(n)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or_else(|| format!("{} is not a Unicode scalar value", short(v)))?;
                done.push(SVal::Char(c));
            }
            MTy::Bool => match v.atom() {
                Some("true") => done.push(SVal::Bool(true)),
                Some("false") => done.push(SVal::Bool(false)),
                _ => return Err(not_a(v)),
            },
            MTy::Unit => match strip_as(v).atom() {
                Some("unit") => done.push(SVal::Unit),
                _ => return Err(not_a(v)),
            },
            MTy::Data(d) => {
                let (Some(data), Some((_, names))) = (p.datas.get(d), e.data_names.get(d)) else {
                    return Err(format!("internal: no data instance {d}"));
                };
                if !data.sort {
                    return Err(format!("{} is not a value sort", data.display));
                }
                let (head, args): (&Sexp, &[Sexp]) = match v {
                    Sexp::List(items) if items.first().and_then(Sexp::atom) != Some("as") => {
                        match items.split_first() {
                            Some((h, rest)) => (h, rest),
                            None => return Err(not_a(v)),
                        }
                    }
                    _ => (strip_as(v), &[]),
                };
                let name = strip_as(head).atom().ok_or_else(|| not_a(v))?;
                let pos = names
                    .iter()
                    .position(|n| n == name)
                    .ok_or_else(|| format!("`{name}` is not a constructor of {}", data.display))?;
                let ctor = &data.ctors[pos];
                if args.len() != ctor.fields.len() {
                    return Err(format!(
                        "`{name}` takes {} fields, not {}: {}",
                        ctor.fields.len(),
                        args.len(),
                        short(v)
                    ));
                }
                nodes += 1;
                if nodes > MAX_NODES {
                    return Err(format!("the value has more than {MAX_NODES} constructors"));
                }
                if depth >= MAX_DEPTH {
                    return Err(format!("the value is nested deeper than {MAX_DEPTH}"));
                }
                work.push(Task::Build {
                    ty: data.member,
                    index: ctor.index,
                    arity: args.len(),
                });
                // Pushed in reverse, so the fields are decoded (and land in `done`) in order.
                for (a, ft) in args.iter().zip(&ctor.fields).rev() {
                    work.push(Task::Decode {
                        v: a,
                        t: ft.clone(),
                        scope,
                        depth: depth + 1,
                    });
                }
            }
        }
    }
    debug_assert_eq!(done.len(), 1);
    done.pop()
        .ok_or_else(|| "internal: nothing was decoded".into())
}

/// The value bound to alias `a`, seen from `scope`, and the scope it is decoded in.
fn lookup<'s>(
    scopes: &[Scope<'s>],
    mut scope: Option<usize>,
    a: &str,
) -> Option<(&'s Sexp, Option<usize>)> {
    while let Some(i) = scope {
        let s = &scopes[i];
        if let Some(v) = s.get(a) {
            return Some((v, s.parent));
        }
        scope = s.parent;
    }
    None
}

/// `C` for `(as C S)`; anything else as it is.
fn strip_as(v: &Sexp) -> &Sexp {
    match v {
        Sexp::List(items) if items.len() == 3 && items[0].atom() == Some("as") => &items[1],
        _ => v,
    }
}

/// A 63-bit bit-vector as alang's Int: two's complement, sign-extended from bit 62.
fn int(v: &Sexp) -> Option<i64> {
    let n = bits(v, 63)?;
    // Shift bit 62 into the sign bit, then back with an arithmetic shift.
    Some(((n << 1) as i64) >> 1)
}

/// The unsigned value of a bit-vector of width `w` (at most 63): `#b` with exactly `w` digits,
/// `#x` with at most ceil(w/4) digits whose value fits in `w` bits, or `(_ bvN w)`.
fn bits(v: &Sexp, w: u32) -> Option<u64> {
    let n = match v {
        Sexp::Atom(a) if a.starts_with("#b") => {
            let d = &a[2..];
            if d.len() != w as usize || !d.bytes().all(|b| b == b'0' || b == b'1') {
                return None;
            }
            u64::from_str_radix(d, 2).ok()?
        }
        Sexp::Atom(a) if a.starts_with("#x") => {
            let d = &a[2..];
            // 63 and 21 aren't multiples of 4: at most ceil(w/4) digits, and the value must fit.
            if d.is_empty()
                || d.len() > w.div_ceil(4) as usize
                || !d.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return None;
            }
            u64::from_str_radix(d, 16).ok()?
        }
        Sexp::List(items) => match &items[..] {
            [Sexp::Atom(u), Sexp::Atom(bv), Sexp::Atom(width)]
                if u == "_" && width.parse::<u32>().ok() == Some(w) =>
            {
                let d = bv.strip_prefix("bv")?;
                if d.is_empty() || !d.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                d.parse::<u64>().ok()?
            }
            _ => return None,
        },
        _ => return None,
    };
    (n >> w == 0).then_some(n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mono::{MCtor, MData, MExpr};
    use crate::sexp::read;

    const INT_MIN: i64 = -(1 << 62);

    fn sx(s: &str) -> Sexp {
        read(&format!("{s}\n")).unwrap().unwrap().0
    }

    /// A program with `List<Int>` (data 0) and nothing else.
    fn list_program() -> (Program, Encoded) {
        let p = Program {
            datas: vec![MData {
                member: (Hash([1; 32]), 0),
                args: vec![MTy::Int],
                display: "List<Int>".into(),
                ctors: vec![
                    MCtor {
                        index: 0,
                        name: "Nil".into(),
                        fields: vec![],
                    },
                    MCtor {
                        index: 1,
                        name: "Cons".into(),
                        fields: vec![MTy::Int, MTy::Data(0)],
                    },
                ],
                sort: true,
            }],
            funs: vec![],
            params: vec![],
            ret: MTy::Data(0),
            body: MExpr::Ctor(0, 0, vec![]),
            sites: vec![],
            assumed: vec![],
            axioms: vec![],
            abstracted: vec![],
            calls: vec![],
            assumes: vec![],
            obligation_calls: vec![],
            assumed_rows: vec![],
            guard: None,
            vias: vec![],
        };
        let e = crate::encode::encode(&p, Default::default());
        (p, e)
    }

    fn scalar(t: MTy, s: &str) -> Result<SVal, String> {
        let (p, e) = list_program();
        decode(&p, &e, &t, &sx(s))
    }

    #[test]
    fn ints_sign_extend_from_bit_62() {
        let ones = format!("#b{}", "1".repeat(63));
        assert_eq!(scalar(MTy::Int, &ones), Ok(SVal::Int(-1)));
        let min = format!("#b1{}", "0".repeat(62));
        assert_eq!(scalar(MTy::Int, &min), Ok(SVal::Int(INT_MIN)));
        let max = format!("#b0{}", "1".repeat(62));
        assert_eq!(scalar(MTy::Int, &max), Ok(SVal::Int(-INT_MIN - 1)));
        assert_eq!(scalar(MTy::Int, "(_ bv5 63)"), Ok(SVal::Int(5)));
        assert_eq!(
            scalar(MTy::Int, "(_ bv9223372036854775807 63)"),
            Ok(SVal::Int(-1))
        );
        assert_eq!(scalar(MTy::Int, "#x0000000000000007"), Ok(SVal::Int(7)));
        assert_eq!(scalar(MTy::Int, "#x7fffffffffffffff"), Ok(SVal::Int(-1)));
        // Wrong widths, digits or values that don't fit.
        for bad in [
            "#b101",
            &format!("#b{}", "0".repeat(64)),
            "#x8000000000000000",
            "(_ bv5 64)",
            "(_ bv9223372036854775808 63)",
            "(_ bvx 63)",
            "7",
            "true",
        ] {
            assert!(scalar(MTy::Int, bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn chars_must_be_scalar_values() {
        let b = |n: u32| format!("#b{n:021b}");
        assert_eq!(scalar(MTy::Char, &b(0x61)), Ok(SVal::Char('a')));
        assert_eq!(
            scalar(MTy::Char, &b(0x10FFFF)),
            Ok(SVal::Char('\u{10FFFF}'))
        );
        assert_eq!(
            scalar(MTy::Char, "(_ bv55295 21)"),
            Ok(SVal::Char('\u{D7FF}'))
        );
        assert_eq!(scalar(MTy::Char, "#x41"), Ok(SVal::Char('A')));
        for bad in [
            b(0xD800),
            b(0xDFFF),
            b(0x110000),
            "#x200000".into(),
            "#x0000041".into(),
        ] {
            assert!(scalar(MTy::Char, &bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn bools_and_unit() {
        assert_eq!(scalar(MTy::Bool, "true"), Ok(SVal::Bool(true)));
        assert_eq!(scalar(MTy::Bool, "false"), Ok(SVal::Bool(false)));
        assert_eq!(scalar(MTy::Unit, "|unit|"), Ok(SVal::Unit));
        assert_eq!(scalar(MTy::Unit, "(as |unit| |T:Unit|)"), Ok(SVal::Unit));
        assert!(scalar(MTy::Bool, "#b1").is_err());
        assert!(scalar(MTy::Unit, "unit2").is_err());
        // Strings are never values here; aliases can stand for Bools.
        assert!(scalar(MTy::Bool, "\"true\"").is_err());
        assert!(scalar(MTy::Int, "\"5\"").is_err());
        assert_eq!(
            scalar(MTy::Bool, "(let ((a!1 false)) a!1)"),
            Ok(SVal::Bool(false))
        );
    }

    #[test]
    fn oversized_bit_vectors_and_error_text() {
        assert!(scalar(MTy::Char, "(_ bv2097152 21)").is_err());
        assert!(scalar(MTy::Char, "(_ bv1 22)").is_err());
        let long = format!("(foo {})", "x ".repeat(100));
        let err = scalar(MTy::Int, &long).unwrap_err();
        assert!(err.ends_with("… is not a Int"), "{err}");
        assert!(err.chars().count() < 100, "{err}");
        let (p, e) = list_program();
        let err = decode(&p, &e, &MTy::Data(0), &sx("true")).unwrap_err();
        assert!(err.contains("List<Int>"), "{err}");
    }

    #[test]
    fn wide_lets_are_hashed() {
        let binds: String = (0..20).map(|i| format!("(k{i} (_ bv{i} 63)) ")).collect();
        assert_eq!(
            scalar(MTy::Int, &format!("(let ({binds}) k17)")),
            Ok(SVal::Int(17))
        );
    }

    fn list(xs: &[i64]) -> SVal {
        let ty = (Hash([1; 32]), 0);
        let mut v = SVal::Ctor {
            ty,
            index: 0,
            args: vec![],
        };
        for &x in xs.iter().rev() {
            v = SVal::Ctor {
                ty,
                index: 1,
                args: vec![SVal::Int(x), v],
            };
        }
        v
    }

    #[test]
    fn constructors_nested_aliased_and_annotated() {
        let (p, e) = list_program();
        let t = MTy::Data(0);
        let d = |s: &str| decode(&p, &e, &t, &sx(s));
        assert_eq!(d("|T:List<Int>.Nil|"), Ok(list(&[])));
        assert_eq!(d("(as |T:List<Int>.Nil| |T:List<Int>|)"), Ok(list(&[])));
        assert_eq!(
            d("(|T:List<Int>.Cons| (_ bv1 63) (|T:List<Int>.Cons| (_ bv2 63) |T:List<Int>.Nil|))"),
            Ok(list(&[1, 2]))
        );
        assert_eq!(
            d(
                "(let ((a!1 (|T:List<Int>.Cons| #x0000000000000002 |T:List<Int>.Nil|))) \
               (|T:List<Int>.Cons| (_ bv1 63) a!1))"
            ),
            Ok(list(&[1, 2]))
        );
        // Nested lets, a parallel binding that sees the outer alias, and shadowing.
        assert_eq!(
            d(
                "(let ((a!1 |T:List<Int>.Nil|)) (let ((a!1 (|T:List<Int>.Cons| (_ bv3 63) a!1)) \
               (a!2 a!1)) (|T:List<Int>.Cons| (_ bv4 63) (|T:List<Int>.Cons| (_ bv5 63) a!1))))"
            ),
            Ok(list(&[4, 5, 3]))
        );
        // An alias can stand for a scalar field too.
        assert_eq!(
            d("(let ((k (_ bv9 63))) (|T:List<Int>.Cons| k |T:List<Int>.Nil|))"),
            Ok(list(&[9]))
        );
        for bad in [
            "|T:List<Int>.Cons|",
            "(|T:List<Int>.Nil| (_ bv1 63))",
            "(|T:List<Int>.Cons| true |T:List<Int>.Nil|)",
            "(|T:Other.Nil|)",
            "()",
            "(let ((a!1)) a!1)",
            "a!9",
        ] {
            assert!(d(bad).is_err(), "{bad}");
        }
    }

    /// z3's shape for a long list: one alias per level, each used by the next.
    fn aliased_chain(n: usize) -> String {
        let mut s = String::from("(let ((a!0 |T:List<Int>.Nil|)) ");
        for i in 1..n {
            s.push_str(&format!(
                "(let ((a!{i} (|T:List<Int>.Cons| (_ bv{i} 63) a!{}))) ",
                i - 1
            ));
        }
        s.push_str(&format!("a!{}", n - 1));
        s.push_str(&")".repeat(n));
        s
    }

    /// `n` conses around Nil, built by hand (the reader caps nesting).
    fn deep_list(n: usize) -> Sexp {
        let mut deep = Sexp::Atom("T:List<Int>.Nil".into());
        for _ in 0..n {
            deep = Sexp::List(vec![
                Sexp::Atom("T:List<Int>.Cons".into()),
                Sexp::Atom("#x1".into()),
                deep,
            ]);
        }
        deep
    }

    /// Drops a deep `Sexp` chain without recursing.
    fn dismantle(mut at: Sexp) {
        while let Sexp::List(mut items) = at {
            at = items.pop().unwrap();
        }
    }

    fn depth(v: &SVal) -> usize {
        let mut depth = 0;
        let mut at = Some(v);
        while let Some(SVal::Ctor { args, .. }) = at {
            depth += 1;
            at = args.get(1);
        }
        depth
    }

    #[test]
    fn long_aliased_lists_decode_without_recursion_and_deeper_ones_fail() {
        // On an ordinary 2 MiB test thread: decoding is iterative, and comparing and dropping
        // are bounded by MAX_DEPTH.
        let (p, e) = list_program();
        let t = MTy::Data(0);
        let n = MAX_DEPTH - 4;
        let v = decode(&p, &e, &t, &sx(&aliased_chain(n))).unwrap();
        assert_eq!(depth(&v), n);
        // Dropping is safe here; cloning and comparing need a bigger stack (module docs).
        crate::on_stack(|| assert_eq!(v.clone(), v));
        drop(v);
        // Exactly MAX_DEPTH constructors (MAX_DEPTH - 1 conses and Nil) decode; one more fails.
        let ok = deep_list(MAX_DEPTH - 1);
        assert_eq!(depth(&decode(&p, &e, &t, &ok).unwrap()), MAX_DEPTH);
        dismantle(ok);
        for n in [MAX_DEPTH, 100_000] {
            let deep = deep_list(n);
            let err = decode(&p, &e, &t, &deep).unwrap_err();
            assert!(err.contains("nested deeper than"), "{err}");
            dismantle(deep);
        }
    }

    #[test]
    fn shared_aliases_cannot_blow_up() {
        // A binary tree type: each alias uses the previous one twice, 2^30 nodes as a tree.
        let (mut p, _) = list_program();
        p.datas.push(MData {
            member: (Hash([2; 32]), 0),
            args: vec![],
            display: "Bin".into(),
            ctors: vec![
                MCtor {
                    index: 0,
                    name: "Leaf".into(),
                    fields: vec![],
                },
                MCtor {
                    index: 1,
                    name: "Fork".into(),
                    fields: vec![MTy::Data(1), MTy::Data(1)],
                },
            ],
            sort: true,
        });
        let e = crate::encode::encode(&p, Default::default());
        let shared = |n: usize| {
            let mut s = String::from("(let ((a!0 |T:Bin.Leaf|)) ");
            for i in 1..=n {
                let j = i - 1;
                s.push_str(&format!("(let ((a!{i} (|T:Bin.Fork| a!{j} a!{j}))) "));
            }
            s.push_str(&format!("a!{n}"));
            s.push_str(&")".repeat(n + 1));
            s
        };
        let small = decode(&p, &e, &MTy::Data(1), &sx(&shared(3))).unwrap();
        assert!(matches!(small, SVal::Ctor { index: 1, .. }));
        let err = decode(&p, &e, &MTy::Data(1), &sx(&shared(30))).unwrap_err();
        assert!(err.contains("more than"), "{err}");
    }
}
