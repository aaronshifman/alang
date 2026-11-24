//! Shrinking a failing input: type-directed candidates, smallest first, accepted greedily.

use alang_types::Ty;

use crate::generate::Gen;
use crate::val::Val;

/// How many candidates each nested position contributes, so deep values don't explode.
const PER_POSITION: usize = 8;

/// Ints closer to 0: halving the distance, then one step.
fn int_candidates(n: i64) -> Vec<i64> {
    let mut out = Vec::new();
    if n < 0 && n != i64::MIN && -n != n {
        out.push(-n);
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

/// Smaller candidates for `v` of type `t`, most promising first.
pub fn candidates(g: &Gen, t: &Ty, v: &Val) -> Vec<Val> {
    let mut out = Vec::new();
    if let Some(m) = g.minimal(t)
        && m.source() != v.source()
    {
        out.push(m);
    }
    match v {
        Val::Int(n) => out.extend(int_candidates(*n).into_iter().map(Val::Int)),
        Val::Float(x) if x.is_finite() && x.trunc() != *x => out.push(Val::Float(x.trunc())),
        Val::Str(s) => {
            let cs: Vec<char> = s.chars().collect();
            out.extend(
                shorter(&cs)
                    .into_iter()
                    .map(|c| Val::Str(c.into_iter().collect())),
            );
        }
        Val::Array(xs) => {
            out.extend(shorter(xs).into_iter().map(Val::Array));
            if let Ty::Con(_, args) = t {
                for (i, x) in xs.iter().enumerate() {
                    for y in candidates(g, &args[0], x).into_iter().take(PER_POSITION) {
                        let mut ys = xs.clone();
                        ys[i] = y;
                        out.push(Val::Array(ys));
                    }
                }
            }
        }
        Val::Ctor { ty, name, args } => {
            let ctors = g.ctors(t);
            let Some((_, fields)) = ctors.iter().find(|(c, _)| &c.name == name) else {
                return out;
            };
            // A subterm of the same type.
            for (a, f) in args.iter().zip(fields) {
                if f == t {
                    out.push(a.clone());
                }
            }
            // One field shrunk.
            for (i, (a, f)) in args.iter().zip(fields).enumerate() {
                for b in candidates(g, f, a).into_iter().take(PER_POSITION) {
                    let mut bs = args.clone();
                    bs[i] = b;
                    out.push(Val::Ctor {
                        ty: *ty,
                        name: name.clone(),
                        args: bs,
                    });
                }
            }
        }
        Val::Unit | Val::Bool(_) | Val::Char(_) | Val::Float(_) => {}
    }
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
            &parse_program("(data (List a) (Nil) (Cons a (List a)))").unwrap(),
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
        vec![Ty::int(), Ty::string(), Ty::app("List", vec![Ty::int()])]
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
}
