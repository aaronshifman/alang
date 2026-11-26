//! Shrinking a failing input: type-directed candidates, smallest first, accepted greedily.

use alang_syntax::INT_MAX;
use alang_types::Ty;

use crate::generate::Gen;
use crate::val::Val;

/// The most candidates each pass (structural, then scalar) offers for one value.
const PASS_CAP: usize = 64;

/// Ints closer to 0: the negation of a negative one (when it is still an alang int), then
/// halving the distance, then one step.
fn int_candidates(n: i64) -> Vec<i64> {
    let mut out = Vec::new();
    if n < 0
        && let Some(m) = n.checked_neg().filter(|m| *m <= INT_MAX)
    {
        out.push(m);
    }
    let mut d = n / 2;
    while d != 0 {
        out.push(n - d);
        d /= 2;
    }
    out
}

/// Shorter versions of `xs`: empty, without either half, without one element.
fn shorter<T: Clone>(xs: &[T]) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    if xs.is_empty() {
        return out;
    }
    out.push(Vec::new());
    let h = xs.len() / 2;
    if h > 0 {
        out.push(xs[h..].to_vec());
        out.push(xs[..h].to_vec());
    }
    for i in 0..xs.len().min(16) {
        let mut ys = xs.to_vec();
        ys.remove(i);
        out.push(ys);
    }
    out
}

/// Whether two values are the same, floats by bits (so NaN equals itself).
fn same(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::Float(x), Val::Float(y)) => x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

/// `xs` with element `i` replaced by `y`; the other elements are cloned, `y` is moved.
fn with(xs: &[Val], i: usize, y: Val) -> Vec<Val> {
    let mut y = Some(y);
    xs.iter()
        .enumerate()
        .map(|(j, x)| if j == i { y.take().unwrap() } else { x.clone() })
        .collect()
}

/// Which kind of candidates a pass offers.
#[derive(Clone, Copy, PartialEq)]
enum Pass {
    Structural,
    Scalar,
}

/// The candidates of one pass for `v`, at most `max`, with each child getting only the
/// capacity left.
fn pass(g: &Gen, p: Pass, t: &Ty, v: &Val, max: usize) -> Vec<Val> {
    let t = &alang_types::ints(t);
    let mut out = Vec::new();
    if max == 0 {
        return out;
    }
    let structural = p == Pass::Structural;
    if structural
        && let Some(m) = g.minimal(t)
        && !same(&m, v)
    {
        out.push(m);
    }
    match v {
        Val::Int(n) if !structural => out.extend(int_candidates(*n).into_iter().map(Val::Int)),
        Val::Float(x) if !structural && x.is_finite() && x.trunc() != *x => {
            out.push(Val::Float(x.trunc()));
        }
        Val::Str(s) if structural => {
            let cs: Vec<char> = s.chars().collect();
            out.extend(
                shorter(&cs)
                    .into_iter()
                    .map(|c| Val::Str(c.into_iter().collect())),
            );
        }
        Val::Bytes(bs) if structural => {
            out.extend(shorter(bs).into_iter().map(Val::Bytes));
        }
        Val::Bytes(bs) => {
            // Each of the first bytes lower: to 0, halved, one less.
            for (i, &b) in bs.iter().enumerate().take(16) {
                let mut seen = Vec::new();
                for c in [0, b / 2, b.wrapping_sub(1)] {
                    if c < b && !seen.contains(&c) {
                        seen.push(c);
                        let mut ys = bs.clone();
                        ys[i] = c;
                        out.push(Val::Bytes(ys));
                    }
                }
            }
        }
        Val::Array(xs) => {
            if structural {
                out.extend(shorter(xs).into_iter().map(Val::Array));
            }
            out.truncate(max);
            if let Ty::Con(_, targs) = t {
                for (i, x) in xs.iter().enumerate() {
                    if out.len() >= max {
                        break;
                    }
                    for y in pass(g, p, &targs[0], x, max - out.len()) {
                        out.push(Val::Array(with(xs, i, y)));
                    }
                }
            }
        }
        Val::Ctor { ty, name, args } => {
            let ctors = g.ctors(t);
            let Some((_, fields)) = ctors.iter().find(|(c, _)| &c.name == name) else {
                out.truncate(max);
                return out;
            };
            if structural {
                // A subterm of the same type.
                for (a, f) in args.iter().zip(fields) {
                    if f == t {
                        out.push(a.clone());
                    }
                }
            }
            out.truncate(max);
            for (i, (a, f)) in args.iter().zip(fields).enumerate() {
                if out.len() >= max {
                    break;
                }
                for b in pass(g, p, f, a, max - out.len()) {
                    out.push(Val::Ctor {
                        ty: *ty,
                        name: name.clone(),
                        args: with(args, i, b),
                    });
                }
            }
        }
        _ => {}
    }
    out.truncate(max);
    out
}

/// Smaller candidates for `v` of type `t`, most promising first: structural ones (smallest
/// value, subterms, shorter strings, byte strings and arrays, anywhere inside), then scalar ones
/// (ints, floats and bytes nearer zero, anywhere inside). Each pass is capped, so the list stays
/// bounded.
pub fn candidates(g: &Gen, t: &Ty, v: &Val) -> Vec<Val> {
    let mut out = pass(g, Pass::Structural, t, v, PASS_CAP);
    out.extend(pass(g, Pass::Scalar, t, v, PASS_CAP));
    out
}

/// Shrinks `args` (of types `tys`) for as long as `fails` holds, trying at most `limit`
/// candidates. Returns the smallest failing input found.
pub fn shrink(
    g: &Gen,
    tys: &[Ty],
    mut args: Vec<Val>,
    limit: u32,
    fails: &mut dyn FnMut(&[Val]) -> bool,
) -> Vec<Val> {
    let mut tries = 0;
    'outer: loop {
        for i in 0..args.len() {
            for c in candidates(g, &tys[i], &args[i]) {
                if tries >= limit {
                    break 'outer;
                }
                tries += 1;
                let mut next = args.clone();
                next[i] = c;
                if fails(&next) {
                    args = next;
                    continue 'outer;
                }
            }
        }
        break;
    }
    args
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_store::Hash;
    use alang_syntax::parse_program;
    use alang_types::{Env, check_program};

    struct AnyData;
    impl alang_store::Resolve for AnyData {
        fn data(&self, _: &str) -> Option<(Hash, u32)> {
            Some((Hash([7; 32]), 0))
        }
        fn term(&self, _: &str) -> Option<(Hash, u32)> {
            None
        }
    }

    fn env() -> Env {
        check_program(
            &Env::new(),
            &parse_program("(data (List a) (Nil) (Cons a (List a)))\n(data (Tree a) (Leaf a) (Node (Tree a) (Tree a)))").unwrap(),
        )
        .unwrap()
        .env
    }

    fn list(xs: &[i64]) -> Val {
        let ty = (Hash([7; 32]), 0);
        xs.iter().rev().fold(
            Val::Ctor {
                ty,
                name: "Nil".into(),
                args: vec![],
            },
            |acc, x| Val::Ctor {
                ty,
                name: "Cons".into(),
                args: vec![Val::Int(*x), acc],
            },
        )
    }

    fn elems(v: &Val) -> Vec<i64> {
        match v {
            Val::Ctor { args, .. } if args.len() == 2 => {
                let Val::Int(n) = args[0] else { panic!() };
                let mut rest = elems(&args[1]);
                rest.insert(0, n);
                rest
            }
            _ => vec![],
        }
    }

    fn roots() -> Vec<Ty> {
        vec![
            Ty::int(),
            Ty::string(),
            Ty::app("List", vec![Ty::int()]),
            Ty::app("Tree", vec![Ty::int()]),
            Ty::app("Array", vec![Ty::int()]),
        ]
    }

    #[test]
    fn ints_shrink_to_the_boundary() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let out = shrink(
            &g,
            &[Ty::int()],
            vec![Val::Int(5000)],
            1000,
            &mut |a| matches!(a[0], Val::Int(n) if n > 100),
        );
        assert_eq!(out, vec![Val::Int(101)]);
    }

    #[test]
    fn lists_shrink_to_two_elements() {
        let e = env();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let out = shrink(&g, &[t], vec![list(&[9, -4, 17, 3, 8])], 1000, &mut |a| {
            elems(&a[0]).len() >= 2
        });
        assert_eq!(out[0].source(), "(Cons 0 (Cons 0 (Nil)))");
    }

    #[test]
    fn duplicates_keep_the_duplicate() {
        let e = env();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let has_dup = |v: &Val| {
            let xs = elems(v);
            (0..xs.len()).any(|i| xs[i + 1..].contains(&xs[i]))
        };
        let out = shrink(&g, &[t], vec![list(&[5, 1, 9, 5, 2])], 1000, &mut |a| {
            has_dup(&a[0])
        });
        let xs = elems(&out[0]);
        assert_eq!(xs.len(), 2, "{xs:?}");
        assert_eq!(xs[0], xs[1]);
    }

    #[test]
    fn strings_shrink_to_the_needed_char() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let out = shrink(
            &g,
            &[Ty::string()],
            vec![Val::Str("abxcd".into())],
            1000,
            &mut |a| matches!(&a[0], Val::Str(s) if s.contains('x')),
        );
        assert_eq!(out, vec![Val::Str("x".into())]);
    }

    #[test]
    fn bytes_shrink_shorter_then_lower() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let v = Val::Bytes(vec![0x80, 0x05]);
        let structural = pass(&g, Pass::Structural, &Ty::bytes(), &v, PASS_CAP);
        assert_eq!(structural[0], Val::Bytes(vec![]));
        assert!(structural.contains(&Val::Bytes(vec![0x05])));
        let scalar = pass(&g, Pass::Scalar, &Ty::bytes(), &v, PASS_CAP);
        let b = |xs: &[u8]| Val::Bytes(xs.to_vec());
        assert_eq!(
            scalar,
            [
                b(&[0x00, 0x05]),
                b(&[0x40, 0x05]),
                b(&[0x7f, 0x05]),
                b(&[0x80, 0x00]),
                b(&[0x80, 0x02]),
                b(&[0x80, 0x04]),
            ]
        );
        // A zero byte offers nothing, and 1 offers only 0.
        assert_eq!(
            pass(&g, Pass::Scalar, &Ty::bytes(), &b(&[0, 1]), PASS_CAP),
            [b(&[0, 0])]
        );
        // Shrinking a failing input finds the byte that matters.
        let out = shrink(
            &g,
            &[Ty::bytes()],
            vec![b(&[9, 0xff, 3])],
            1000,
            &mut |a| matches!(&a[0], Val::Bytes(bs) if bs.iter().any(|&x| x > 0x10)),
        );
        assert_eq!(out, vec![b(&[0x11])]);
    }

    #[test]
    fn the_limit_bounds_the_work() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let mut calls = 0;
        shrink(&g, &[Ty::int()], vec![Val::Int(1 << 40)], 5, &mut |_| {
            calls += 1;
            false
        });
        assert_eq!(calls, 5);
    }

    #[test]
    fn int_min_never_negates_out_of_range() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        for c in candidates(&g, &Ty::int(), &Val::Int(alang_syntax::INT_MIN)) {
            let Val::Int(n) = c else { panic!() };
            assert!(n <= alang_syntax::INT_MAX, "{n}");
        }
        let out = shrink(
            &g,
            &[Ty::int()],
            vec![Val::Int(alang_syntax::INT_MIN)],
            1000,
            &mut |_| true,
        );
        assert_eq!(out, vec![Val::Int(0)]);
    }

    #[test]
    fn negative_ints_shrink_toward_zero() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let out = shrink(
            &g,
            &[Ty::int()],
            vec![Val::Int(-500)],
            1000,
            &mut |a| matches!(a[0], Val::Int(n) if n < -100),
        );
        assert_eq!(out, vec![Val::Int(-101)]);
    }

    #[test]
    fn deep_deletions_are_offered() {
        let e = env();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let out = shrink(&g, &[t], vec![list(&[1, 1000, 5, 100])], 1000, &mut |a| {
            let xs = elems(&a[0]);
            xs.len() >= 2 && xs[0] == 1 && xs[1] == 1000 && xs.contains(&100)
        });
        assert_eq!(elems(&out[0]), vec![1, 1000, 100]);
    }

    #[test]
    fn trees_shrink_to_a_subterm() {
        let e = env();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("Tree", vec![Ty::int()]);
        let ty = (Hash([7; 32]), 0);
        let leaf = |n| Val::Ctor {
            ty,
            name: "Leaf".into(),
            args: vec![Val::Int(n)],
        };
        let tree = Val::Ctor {
            ty,
            name: "Node".into(),
            args: vec![leaf(5), leaf(7)],
        };
        let out = shrink(&g, &[t], vec![tree], 1000, &mut |a| {
            matches!(&a[0], Val::Ctor { name, args, .. }
                if name == "Leaf" && matches!(args[0], Val::Int(n) if n >= 5))
        });
        assert_eq!(out[0].source(), "(Leaf 5)");
    }

    #[test]
    fn arrays_shrink_shorter_and_their_elements_shrink() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("Array", vec![Ty::int()]);
        let arr = Val::Array(vec![Val::Int(9), Val::Int(4), Val::Int(7)]);
        let out = shrink(
            &g,
            &[t],
            vec![arr],
            1000,
            &mut |a| matches!(&a[0], Val::Array(xs) if xs.len() >= 2 && matches!(xs[0], Val::Int(n) if n >= 3)),
        );
        assert_eq!(out[0].source(), "(array 3 0)");
    }

    #[test]
    fn the_second_argument_shrinks_while_the_first_stays() {
        let e = Env::new();
        let g = Gen::new(&e, &AnyData, &roots());
        let out = shrink(
            &g,
            &[Ty::int(), Ty::int()],
            vec![Val::Int(50), Val::Int(5000)],
            1000,
            &mut |a| a[0] == Val::Int(50) && matches!(a[1], Val::Int(n) if n > 100),
        );
        assert_eq!(out, vec![Val::Int(50), Val::Int(101)]);
    }

    #[test]
    fn long_lists_stay_cheap() {
        let e = env();
        let g = Gen::new(&e, &AnyData, &roots());
        let t = Ty::app("List", vec![Ty::int()]);
        let xs: Vec<i64> = (0..400).map(|i| i % 5 + 1).collect();
        let v = list(&xs);
        assert!(candidates(&g, &t, &v).len() <= 128);
        let out = shrink(&g, &[t], vec![v], 1000, &mut |a| elems(&a[0]).len() >= 3);
        assert_eq!(out[0].source(), "(Cons 0 (Cons 0 (Cons 0 (Nil))))");
    }
}
