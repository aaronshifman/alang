//! Generating values from checked types.

use std::collections::BTreeSet;

use alang_store::Resolve;
use alang_syntax::{INT_MAX, INT_MIN};
use alang_types::{CtorInfo, Env, Sizes, Ty};

use crate::rng::Rng;
use crate::val::Val;

pub const EDGE_INTS: [i64; 5] = [0, 1, -1, INT_MIN, INT_MAX];
/// The floats every float law should meet (S5-5). About 1 in 10 sampled Floats is an edge value:
/// half of those one of [`SPECIAL_FLOATS`], half one of [`EDGE_MAGNITUDES`].
pub const SPECIAL_FLOATS: [f64; 5] = [0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN];
/// Subnormals, the smallest normals, the largest finite values, and huge and tiny magnitudes.
/// Deliberately asymmetric, as N5a A1 lists it: the largest subnormal, 1e-300 and EPSILON
/// appear only positive, and their negatives are not drawn.
pub const EDGE_MAGNITUDES: [f64; 11] = [
    f64::from_bits(1), // smallest subnormal, 4.9e-324
    -f64::from_bits(1),
    f64::from_bits(0x000f_ffff_ffff_ffff), // largest subnormal
    f64::MIN_POSITIVE,
    -f64::MIN_POSITIVE,
    f64::MAX,
    f64::MIN,
    1.0e300,
    -1.0e300,
    1.0e-300,
    f64::EPSILON,
];
/// The sampler's version: bump it when what [`Gen::value`] draws changes, so cached sampled
/// verdicts re-run (N5a A2). 1: edge magnitudes, 1/10 edge floats. It is also part of the
/// adequacy cache key, so a bump re-scores cached adequacy results too.
pub const GENERATOR_VERSION: u32 = 1;
/// The bytes generated more often than chance, and the ones byte strings are enumerated over.
pub const EDGE_BYTES: [u8; 5] = [0x00, 0x01, 0x7f, 0x80, 0xff];
/// Non-ASCII characters, so byte-offset string handling gets exercised.
const WIDE_CHARS: [char; 5] = ['é', 'ß', 'λ', '中', '😀'];

// Which constructors can build a value, and which one ends a value when the size runs out,
// come from `alang_types::Sizes`, the same analysis `generatable` uses, so generation never
// fails for a type the store accepted.

/// The data types values of type `t` can contain, by name: through a generate-via type's
/// pseudo-constructor too, so the representation its values are built from is included (A2).
pub fn data_names(env: &Env, t: &Ty, out: &mut BTreeSet<String>) {
    match t {
        Ty::Con(n, args) => {
            for a in args {
                data_names(env, a, out);
            }
            if let Some(d) = env.data(n)
                && out.insert(n.clone())
            {
                for c in d.ctors.iter().chain(d.via_ctor.as_deref()) {
                    for f in &c.fields {
                        data_names(env, f, out);
                    }
                }
            }
        }
        Ty::Fun(a, _, r) => {
            data_names(env, a, out);
            data_names(env, r, out);
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => {}
    }
}

/// Generates values of the checker's types, naming data types through `resolve`.
pub struct Gen<'a> {
    pub env: &'a Env,
    pub resolve: &'a dyn Resolve,
    sizes: Sizes<'a>,
    /// Constructors the value being generated may still build.
    nodes: std::cell::Cell<u32>,
}

impl<'a> Gen<'a> {
    /// A generator for values of the types `roots` and everything inside them.
    pub fn new(env: &'a Env, resolve: &'a dyn Resolve, roots: &[Ty]) -> Gen<'a> {
        Gen {
            env,
            resolve,
            sizes: Sizes::new(env, roots),
            nodes: std::cell::Cell::new(0),
        }
    }

    /// A random value of type `t` at `size`. Fails, with the reason, only for a type that cannot
    /// be generated, such as a GADT index that no constructor builds.
    ///
    /// A value has a budget of `8 * size + 32` constructors. When it runs out, the rest of the
    /// value is completed with smallest values, so it stays finite and bounded.
    pub fn value(&self, rng: &mut Rng, t: &Ty, size: u32) -> Result<Val, String> {
        self.nodes.set(size.saturating_mul(8).saturating_add(32));
        self.go(rng, t, size)
    }

    fn go(&self, rng: &mut Rng, t: &Ty, size: u32) -> Result<Val, String> {
        // Clamp so `s * s * 8` cannot overflow for huge sizes.
        let s = i64::from(size.min(1 << 15));
        match t {
            Ty::Con(n, args) => match n.as_str() {
                "Unit" => Ok(Val::Unit),
                "Bool" => Ok(Val::Bool(rng.chance(1, 2))),
                "Int" => Ok(Val::Int(if rng.chance(1, 8) {
                    EDGE_INTS[rng.below(5) as usize]
                } else {
                    rng.range(-s * s, s * s)
                })),
                "Float" => Ok(Val::Float(if rng.chance(1, 10) {
                    if rng.chance(1, 2) {
                        SPECIAL_FLOATS[rng.below(5) as usize]
                    } else {
                        EDGE_MAGNITUDES[rng.below(11) as usize]
                    }
                } else {
                    rng.range(-s * s * 8, s * s * 8) as f64 / 8.0
                })),
                "Char" => Ok(Val::Char(self.char(rng))),
                "String" => {
                    let len = rng.range(0, s) as usize;
                    Ok(Val::Str((0..len).map(|_| self.char(rng)).collect()))
                }
                "Bytes" => {
                    let len = rng.range(0, s) as usize;
                    Ok(Val::Bytes(
                        (0..len)
                            .map(|_| {
                                if rng.chance(1, 4) {
                                    EDGE_BYTES[rng.below(5) as usize]
                                } else {
                                    rng.below(256) as u8
                                }
                            })
                            .collect(),
                    ))
                }
                "Array" => {
                    // Elements with no finite value leave only the empty array.
                    let len = if self.sizes.finite(&args[0]) {
                        rng.range(0, s) as usize
                    } else {
                        0
                    };
                    let xs = (0..len)
                        .map(|_| self.go(rng, &args[0], size / 2))
                        .collect::<Result<_, _>>()?;
                    Ok(Val::Array(xs))
                }
                _ => self.data(rng, n, args, size),
            },
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => self.go(rng, &Ty::int(), size),
            Ty::Fun(..) => Err("functions cannot be generated".into()),
            Ty::Row(..) | Ty::RowGen(_) => Err("effect rows cannot be generated".into()),
        }
    }

    fn char(&self, rng: &mut Rng) -> char {
        if rng.chance(1, 10) {
            WIDE_CHARS[rng.below(5) as usize]
        } else {
            char::from(rng.range(0x20, 0x7e) as u8)
        }
    }

    /// The constructors generation may choose for a value of `t` (a data type), with their field
    /// types.
    pub fn ctors(&self, t: &Ty) -> Vec<(&'a CtorInfo, Vec<Ty>)> {
        self.sizes.usable(t)
    }

    /// Whether `t` has a finite value that can be generated (and so enumerated).
    pub fn finite(&self, t: &Ty) -> bool {
        self.sizes.finite(t)
    }

    /// Whether every constructor that can build the data type `t` is one [`Self::ctors`] gives.
    pub fn all_usable(&self, t: &Ty) -> bool {
        self.sizes.all_usable(t)
    }

    fn data(&self, rng: &mut Rng, n: &str, args: &[Ty], size: u32) -> Result<Val, String> {
        let ty = self
            .resolve
            .data(n)
            .ok_or_else(|| format!("unknown data type `{n}`"))?;
        let t = Ty::Con(n.to_string(), args.to_vec());
        // Terminates because: at size 0 `base` is used, whose fields have strictly smaller
        // heights, and every field gets a strictly smaller size. The node budget bounds the
        // total: once it is spent, every further data node is a `base` one with size-0 fields.
        let size = if self.nodes.get() == 0 {
            0
        } else {
            self.nodes.set(self.nodes.get() - 1);
            size
        };
        let base = self.sizes.base(&t);
        let (c, fields) = if size == 0 || rng.chance(1, size as u64 + 1) {
            base.ok_or_else(|| format!("no value of `{n}` can be generated"))?
        } else {
            let pool = self.ctors(&t);
            if pool.is_empty() {
                return Err(format!("no value of `{n}` can be generated"));
            }
            // Recursion continues with probability size/(size+1): the non-base constructors.
            let rest: Vec<_> = pool
                .iter()
                .filter(|(c, _)| base.as_ref().is_none_or(|(b, _)| b.name != c.name))
                .collect();
            match rest.len() {
                0 => pool[0].clone(),
                k => (*rest[rng.below(k as u64) as usize]).clone(),
            }
        };
        // Fields of exactly the parent type share the budget; the others get half of it.
        let t = alang_types::ints(&t);
        let r = fields.iter().filter(|f| **f == t).count().max(1) as u32;
        let rest = size.saturating_sub(1);
        let args = fields
            .iter()
            .map(|f| self.go(rng, f, if *f == t { rest / r } else { rest / 2 }))
            .collect::<Result<_, _>>()?;
        Ok(Val::Ctor {
            ty,
            name: c.name.clone(),
            args,
        })
    }

    /// The smallest value of type `t`: what shrinking tries first.
    pub fn minimal(&self, t: &Ty) -> Option<Val> {
        match t {
            Ty::Con(n, _) => match n.as_str() {
                "Unit" => Some(Val::Unit),
                "Bool" => Some(Val::Bool(false)),
                "Int" => Some(Val::Int(0)),
                "Float" => Some(Val::Float(0.0)),
                "Char" => Some(Val::Char('a')),
                "String" => Some(Val::Str(String::new())),
                "Bytes" => Some(Val::Bytes(Vec::new())),
                "Array" => Some(Val::Array(Vec::new())),
                _ => {
                    let ty = self.resolve.data(n)?;
                    let (c, fields) = self.sizes.base(t)?;
                    let args = fields
                        .iter()
                        .map(|f| self.minimal(f))
                        .collect::<Option<_>>()?;
                    Some(Val::Ctor {
                        ty,
                        name: c.name.clone(),
                        args,
                    })
                }
            },
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => Some(Val::Int(0)),
            Ty::Fun(..) | Ty::Row(..) | Ty::RowGen(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;
    use alang_store::Hash;
    use alang_syntax::parse_program;
    use alang_types::check_program;

    struct AnyData;
    impl alang_store::Resolve for AnyData {
        fn data(&self, _: &str) -> Option<(Hash, u32)> {
            Some((Hash([7; 32]), 0))
        }
        fn term(&self, _: &str) -> Option<(Hash, u32)> {
            None
        }
    }

    fn env(src: &str) -> Env {
        check_program(&Env::new(), &parse_program(src).unwrap())
            .unwrap()
            .env
    }

    /// Every type the tests generate.
    fn roots() -> Vec<Ty> {
        let list = |t| Ty::app("List", vec![t]);
        vec![
            list(Ty::int()),
            list(Ty::string()),
            list(Ty::float()),
            list(Ty::bytes()),
            Ty::app("Expr", vec![Ty::int()]),
            Ty::app("Expr", vec![Ty::bool()]),
            Ty::app("Tree", vec![Ty::int()]),
            Ty::app("Wrap", vec![Ty::int()]),
            Ty::app("Array", vec![Ty::fun(Ty::int(), Ty::int())]),
        ]
    }

    const DATA: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
        (data (Expr t) (Lit : (-> Int (Expr Int))) (BoolLit : (-> Bool (Expr Bool))) \
           (IsZero : (-> (Expr Int) (Expr Bool))))\n\
        (data (Tree a) (Leaf a) (Node (Tree a) (Tree a)))\n\
        (data (Wrap a) (Wrapped (List a)))";

    fn count_nodes(v: &Val) -> usize {
        match v {
            Val::Ctor { args, .. } => 1 + args.iter().map(count_nodes).sum::<usize>(),
            _ => 0,
        }
    }

    fn list_len(v: &Val) -> usize {
        match v {
            Val::Ctor { args, .. } if args.len() == 2 => 1 + list_len(&args[1]),
            _ => 0,
        }
    }

    #[test]
    fn lists_grow_with_the_size() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let mut rng = Rng::new(5);
        let lens: Vec<usize> = (0..200)
            .map(|_| list_len(&g.value(&mut rng, &t, 30).unwrap()))
            .collect();
        assert!(lens.iter().any(|&l| l >= 10), "{lens:?}");
        assert!(lens.iter().any(|&l| l != lens[0]));
    }

    #[test]
    fn trees_stay_bounded() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("Tree", vec![Ty::int()]);
        let mut rng = Rng::new(6);
        for _ in 0..200 {
            let v = g.value(&mut rng, &t, 30).unwrap();
            assert!(count_nodes(&v) <= 64, "{}", v.source());
        }
    }

    #[test]
    fn arrays_of_ungeneratable_elements_are_empty() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("Array", vec![Ty::fun(Ty::int(), Ty::int())]);
        let mut rng = Rng::new(7);
        for size in 0..20 {
            assert_eq!(g.value(&mut rng, &t, size).unwrap().source(), "(array)");
        }
    }

    #[test]
    fn deeply_nested_types_stay_bounded() {
        let src = "(data L1 (N1) (C1 L2 L1))\n(data L2 (N2) (C2 L3 L2))\n\
            (data L3 (N3) (C3 L4 L3))\n(data L4 (N4) (C4 Int L4))";
        let e = env(src);
        let t = Ty::Con("L1".into(), vec![]);
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let mut rng = Rng::new(8);
        for _ in 0..200 {
            let v = g.value(&mut rng, &t, 30).unwrap();
            assert!(count_nodes(&v) <= 2000, "{}", count_nodes(&v));
        }
    }

    #[test]
    fn mutually_recursive_types_stay_bounded() {
        let src = "(data Expr (Lit Int) (Do Stmt))\n(data Stmt (Skip) (Seq Expr Expr))";
        let e = env(src);
        let t = Ty::Con("Expr".into(), vec![]);
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let mut rng = Rng::new(9);
        let (mut lit, mut dos) = (false, false);
        for _ in 0..200 {
            let v = g.value(&mut rng, &t, 30).unwrap();
            assert!(count_nodes(&v) <= 2000, "{}", count_nodes(&v));
            match &v {
                Val::Ctor { name, .. } if name == "Lit" => lit = true,
                _ => dos = true,
            }
        }
        assert!(lit && dos);
    }

    #[test]
    fn lists_of_lists_have_long_spines() {
        let e = env(DATA);
        let t = Ty::app("List", vec![Ty::app("List", vec![Ty::int()])]);
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let mut rng = Rng::new(10);
        let longest = (0..200)
            .map(|_| list_len(&g.value(&mut rng, &t, 30).unwrap()))
            .max()
            .unwrap();
        assert!(longest >= 8, "{longest}");
    }

    #[test]
    fn data_names_follows_nested_fields() {
        let e = env(DATA);
        let mut out = BTreeSet::new();
        data_names(&e, &Ty::app("Wrap", vec![Ty::int()]), &mut out);
        assert!(out.contains("List") && out.contains("Wrap"), "{out:?}");
    }

    /// Whether `v` is a value of `(P a)` where `a` is `Int` nested in `MkPair2` `depth` times.
    fn is_p(v: &Val, depth: u32) -> bool {
        fn pairs(v: &Val, depth: u32) -> bool {
            match v {
                Val::Int(_) => depth == 0,
                Val::Ctor { name, args, .. } if name == "MkPair2" && depth > 0 => {
                    args.len() == 2 && args.iter().all(|a| pairs(a, depth - 1))
                }
                _ => false,
            }
        }
        match v {
            Val::Ctor { name, args, .. } if name == "PL" => {
                args.len() == 1 && pairs(&args[0], depth)
            }
            Val::Ctor { name, args, .. } if name == "PN" => {
                args.len() == 1 && is_p(&args[0], depth + 1)
            }
            _ => false,
        }
    }

    #[test]
    fn non_regular_types_generate_well_formed_bounded_values() {
        // Each `PN` doubles the type of what it holds: (P a), (P (Pair2 a a)), ...
        let e = env("(data (Pair2 a b) (MkPair2 a b))\n(data (P a) (PL a) (PN (P (Pair2 a a))))");
        let t = Ty::app("P", vec![Ty::int()]);
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        assert_eq!(g.minimal(&t).unwrap().source(), "(PL 0)");
        let mut rng = Rng::new(11);
        let mut nested = false;
        for size in 0..=100 {
            for _ in 0..5 {
                let v = g.value(&mut rng, &t, size).unwrap();
                assert!(is_p(&v, 0), "{}", v.source());
                assert!(count_nodes(&v) <= 1000, "{}", count_nodes(&v));
                nested |= v.source().starts_with("(PN (PN");
            }
        }
        assert!(nested);
    }

    fn is_int_list(v: &Val) -> bool {
        match v {
            Val::Ctor { name, args, .. } if name == "Nil" => args.is_empty(),
            Val::Ctor { name, args, .. } if name == "Cons" => {
                matches!(args[0], Val::Int(_)) && is_int_list(&args[1])
            }
            _ => false,
        }
    }

    #[test]
    fn lists_are_well_formed_and_size_zero_is_nil() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let mut rng = Rng::new(1);
        for size in 0..=30 {
            for _ in 0..10 {
                let v = g.value(&mut rng, &t, size).unwrap();
                assert!(is_int_list(&v), "{}", v.source());
                if size == 0 {
                    assert_eq!(v.source(), "(Nil)");
                }
            }
        }
    }

    #[test]
    fn ints_stay_in_range_or_are_edges() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let mut rng = Rng::new(2);
        for _ in 0..500 {
            let Val::Int(n) = g.value(&mut rng, &Ty::int(), 5).unwrap() else {
                panic!()
            };
            assert!((-25..=25).contains(&n) || EDGE_INTS.contains(&n), "{n}");
        }
    }

    #[test]
    fn gadt_indices_filter_constructors() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let mut rng = Rng::new(3);
        for _ in 0..50 {
            let v = g
                .value(&mut rng, &Ty::app("Expr", vec![Ty::int()]), 10)
                .unwrap();
            assert!(v.source().starts_with("(Lit "), "{}", v.source());
            let b = g
                .value(&mut rng, &Ty::app("Expr", vec![Ty::bool()]), 10)
                .unwrap();
            let s = b.source();
            assert!(
                s.starts_with("(BoolLit ") || s.starts_with("(IsZero (Lit "),
                "{s}"
            );
        }
    }

    #[test]
    fn the_same_seed_gives_the_same_values() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::string()]);
        let run = |seed| {
            let mut rng = Rng::new(seed);
            (0..20)
                .map(|s| g.value(&mut rng, &t, s).unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(run(9), run(9));
        assert_ne!(run(9), run(10));
    }

    #[test]
    fn minimal_values() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        assert_eq!(
            g.minimal(&Ty::app("List", vec![Ty::int()]))
                .unwrap()
                .source(),
            "(Nil)"
        );
        assert_eq!(
            g.minimal(&Ty::app("Expr", vec![Ty::int()]))
                .unwrap()
                .source(),
            "(Lit 0)"
        );
        assert_eq!(g.minimal(&Ty::string()).unwrap(), Val::Str(String::new()));
        assert_eq!(g.minimal(&Ty::bytes()), Some(Val::Bytes(Vec::new())));
    }

    #[test]
    fn bytes_stay_within_the_size_and_include_edges() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let mut rng = Rng::new(5);
        let (mut edges, mut others, mut longest) = (0, 0, 0);
        for _ in 0..200 {
            let Val::Bytes(bs) = g.value(&mut rng, &Ty::bytes(), 10).unwrap() else {
                panic!()
            };
            assert!(bs.len() <= 10, "{bs:?}");
            longest = longest.max(bs.len());
            for b in bs {
                if EDGE_BYTES.contains(&b) {
                    edges += 1;
                } else {
                    others += 1;
                }
            }
        }
        assert_eq!(longest, 10);
        assert!(edges > 0 && others > 0, "{edges} edges, {others} others");
    }

    #[test]
    fn values_round_trip_through_json() {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, &roots());
        let mut rng = Rng::new(4);
        for t in [
            Ty::app("List", vec![Ty::float()]),
            Ty::app("Array", vec![Ty::char()]),
            Ty::app("Expr", vec![Ty::bool()]),
            Ty::app("List", vec![Ty::bytes()]),
        ] {
            let args: Vec<Val> = (0..10).map(|_| g.value(&mut rng, &t, 8).unwrap()).collect();
            let back = crate::val::args_from_json(&crate::val::args_json(&args)).unwrap();
            assert_eq!(
                back.iter().map(Val::source).collect::<Vec<_>>(),
                args.iter().map(Val::source).collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn floats_include_every_edge_about_a_tenth_of_the_time() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let mut rng = Rng::new(11);
        let edges: Vec<u64> = SPECIAL_FLOATS
            .iter()
            .chain(&EDGE_MAGNITUDES)
            .map(|x| x.to_bits())
            .collect();
        let mut seen = std::collections::BTreeSet::new();
        let mut n_edge = 0;
        for _ in 0..10_000 {
            let Val::Float(x) = g.value(&mut rng, &Ty::float(), 30).unwrap() else {
                panic!()
            };
            if edges.contains(&x.to_bits()) {
                n_edge += 1;
                seen.insert(x.to_bits());
            } else {
                assert!(x.is_finite() && x.abs() <= 900.0, "{x}");
            }
        }
        // 1/10 edges, plus the rare ordinary 0.0.
        assert!((850..=1150).contains(&n_edge), "{n_edge}");
        assert_eq!(seen.len(), edges.len(), "every edge value appears");
    }
}
