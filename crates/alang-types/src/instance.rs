//! A paused frame's type instance, read from its locals' values (D1.5, GHCi-style). A value's
//! shape is exactly its type at that instance where it shows one: `(Cons 3 Nil)` is a
//! `(List Int)`, `Nil` a `(List ?)`, and a function shows nothing.

use crate::env::Env;
use crate::ty::Ty;

/// The most nodes read from one local's value; past it, the rest is `Opaque(Cut)`.
pub const SHAPE_NODES: usize = 64;

/// What a paused local holds, as far as its type can be read from it. `D` names a data type:
/// the interpreter gives its `(group, member)`, the checker needs its name in `Env`
/// (`Shape::named`).
#[derive(Debug, Clone, PartialEq)]
pub enum Shape<D> {
    /// A value of a built-in type without parameters (`Int`, `Float`, `Bool`, `Char`, `String`,
    /// `Bytes`, `Unit`, `Scope`, `Conn`, `Listener`, `TlsConn`).
    Scalar(&'static str),
    /// A constructor value: its data type, the constructor's position among the type's
    /// constructors, and its fields.
    Ctor {
        ty: D,
        index: usize,
        fields: Vec<Shape<D>>,
    },
    /// A built-in container with one parameter (`Array`, `Ref`, `Mutex`) and what it holds
    /// (nothing for an empty array).
    Holds(&'static str, Vec<Shape<D>>),
    /// Nothing about its type can be read.
    Opaque(Opacity),
}

/// Why a value's type can't be read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opacity {
    /// A function (a closure or a continuation).
    Function,
    /// A runtime object that doesn't record what it holds: a task, channel, or quoted code.
    Object,
    /// Past `SHAPE_NODES`.
    Cut,
    /// A local the frame no longer holds, a data type the checker has no name for, or a
    /// constructor the program doesn't have.
    Unknown,
}

impl<D> Shape<D> {
    /// The shape with its data types named by `name`; a type `name` has no name for is
    /// `Opaque(Unknown)`.
    pub fn named<E>(self, name: &mut impl FnMut(&D) -> Option<E>) -> Shape<E> {
        match self {
            Shape::Scalar(s) => Shape::Scalar(s),
            Shape::Ctor { ty, index, fields } => match name(&ty) {
                Some(ty) => Shape::Ctor {
                    ty,
                    index,
                    fields: fields.into_iter().map(|f| f.named(name)).collect(),
                },
                None => Shape::Opaque(Opacity::Unknown),
            },
            Shape::Holds(c, xs) => Shape::Holds(c, xs.into_iter().map(|x| x.named(name)).collect()),
            Shape::Opaque(o) => Shape::Opaque(o),
        }
    }
}

/// A type read from a shape, with holes where the value says nothing.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Read {
    /// Nothing is known here.
    Hole,
    /// A type constructor applied to what is known of its arguments.
    Con(String, Vec<Read>),
}

impl Read {
    /// `self` and `other` together, holes filled from either side; `None` if they clash.
    fn merge(&self, other: &Read) -> Option<Read> {
        match (self, other) {
            (Read::Hole, r) | (r, Read::Hole) => Some(r.clone()),
            (Read::Con(n, xs), Read::Con(m, ys)) if n == m && xs.len() == ys.len() => {
                let args = xs.iter().zip(ys).map(|(x, y)| x.merge(y));
                Some(Read::Con(n.clone(), args.collect::<Option<_>>()?))
            }
            _ => None,
        }
    }

    /// The type, when no hole is left.
    pub(crate) fn ground(&self) -> Option<Ty> {
        match self {
            Read::Hole => None,
            Read::Con(n, xs) => Some(Ty::Con(
                n.clone(),
                xs.iter().map(Read::ground).collect::<Option<_>>()?,
            )),
        }
    }
}

/// The type `s` shows. A constructor's type is its result type, its scheme variables read
/// from its fields; a clash inside one value (impossible in a well-typed run) is a hole, and
/// stays one whatever a later field shows.
pub(crate) fn read(env: &Env, s: &Shape<String>) -> Read {
    match s {
        Shape::Scalar(n) => Read::Con(n.to_string(), vec![]),
        Shape::Holds(c, xs) => {
            let elem = xs
                .iter()
                .try_fold(Read::Hole, |acc, x| acc.merge(&read(env, x)))
                .unwrap_or(Read::Hole);
            Read::Con(c.to_string(), vec![elem])
        }
        Shape::Ctor { ty, index, fields } => {
            let Some(c) = env.data(ty).and_then(|d| d.ctors.get(*index)) else {
                return Read::Hole;
            };
            if c.fields.len() != fields.len() {
                return Read::Hole;
            }
            let mut vars = vec![Some(Read::Hole); c.scheme.vars.len()];
            for (ft, f) in c.fields.iter().zip(fields) {
                bind_gens(ft, &read(env, f), &mut vars);
            }
            let vars: Vec<Read> = vars.into_iter().map(|v| v.unwrap_or(Read::Hole)).collect();
            Read::Con(
                ty.clone(),
                c.result.iter().map(|r| instantiate(r, &vars)).collect(),
            )
        }
        Shape::Opaque(_) => Read::Hole,
    }
}

/// Reads scheme variables (`Gen(i)`) from `r`, which a field of type `t` shows. A variable
/// two readings clash on is `None` from then on.
fn bind_gens(t: &Ty, r: &Read, vars: &mut [Option<Read>]) {
    match (t, r) {
        (_, Read::Hole) => {}
        (Ty::Gen(i), r) => {
            if let Some(v) = vars.get_mut(*i as usize) {
                *v = v.as_ref().and_then(|v| v.merge(r));
            }
        }
        (Ty::Con(n, ts), Read::Con(m, rs)) if n == m && ts.len() == rs.len() => {
            ts.iter().zip(rs).for_each(|(t, r)| bind_gens(t, r, vars))
        }
        _ => {}
    }
}

/// `t`, a constructor's result argument, with its scheme variables read as `vars`. Anything
/// else (a row) is a hole.
fn instantiate(t: &Ty, vars: &[Read]) -> Read {
    match t {
        Ty::Gen(i) => vars.get(*i as usize).cloned().unwrap_or(Read::Hole),
        Ty::Con(n, ts) => Read::Con(n.clone(), ts.iter().map(|t| instantiate(t, vars)).collect()),
        _ => Read::Hole,
    }
}

/// What the locals' values say about a frame's `n` type variables.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Solved {
    /// Each variable's reading, merged over every local that mentions it.
    pub(crate) reads: Vec<Read>,
    /// The variables two readings disagree on.
    pub(crate) clashed: Vec<bool>,
}

/// Solves the frame's `n` type variables from `locals`: each local's static type (zonked), and
/// its shape. `var` says which types are the variables (by index).
pub(crate) fn solve(
    env: &Env,
    locals: &[(Ty, &Shape<String>)],
    n: usize,
    var: &dyn Fn(&Ty) -> Option<usize>,
) -> Solved {
    let mut s = Solved {
        reads: vec![Read::Hole; n],
        clashed: vec![false; n],
    };
    for (t, shape) in locals {
        s.take(t, &read(env, shape), var);
    }
    s
}

impl Solved {
    /// Merges what `r`, a local's reading, says about the variables in `t`, its static type.
    fn take(&mut self, t: &Ty, r: &Read, var: &dyn Fn(&Ty) -> Option<usize>) {
        if *r == Read::Hole {
            return;
        }
        if let Some(i) = var(t) {
            match self.reads[i].merge(r) {
                Some(m) => self.reads[i] = m,
                None => self.clashed[i] = true,
            }
            return;
        }
        // A constructor the reading doesn't match says nothing (a shape is exactly its value's
        // type, so this can't happen in a well-typed run); it is ignored on purpose.
        if let (Ty::Con(n, ts), Read::Con(m, rs)) = (t, r)
            && n == m
            && ts.len() == rs.len()
        {
            ts.iter().zip(rs).for_each(|(t, r)| self.take(t, r, var));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::parse_program;

    const DATA: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
                        (data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))))\n\
                        (data (T a) (T a a a))";

    fn env() -> Env {
        crate::check_program(&Env::new(), &parse_program(DATA).unwrap())
            .unwrap()
            .env
    }

    fn int() -> Shape<String> {
        Shape::Scalar("Int")
    }

    fn ctor(ty: &str, index: usize, fields: Vec<Shape<String>>) -> Shape<String> {
        Shape::Ctor {
            ty: ty.into(),
            index,
            fields,
        }
    }

    fn nil() -> Shape<String> {
        ctor("List", 0, vec![])
    }

    fn cons(x: Shape<String>, xs: Shape<String>) -> Shape<String> {
        ctor("List", 1, vec![x, xs])
    }

    fn con(n: &str, xs: Vec<Ty>) -> Ty {
        Ty::Con(n.into(), xs)
    }

    #[test]
    fn nested_data_reads_its_arguments_from_its_fields() {
        let e = env();
        let pair = ctor("Pair", 0, vec![int(), Shape::Scalar("String")]);
        let r = read(&e, &cons(pair, nil()));
        assert_eq!(
            r.ground(),
            Some(con(
                "List",
                vec![con("Pair", vec![Ty::int(), Ty::string()])]
            ))
        );
        // An empty list says nothing about its elements.
        assert_eq!(read(&e, &nil()).ground(), None);
        // A GADT constructor's type is its result type.
        assert_eq!(
            read(&e, &ctor("Expr", 0, vec![int()])).ground(),
            Some(con("Expr", vec![Ty::int()]))
        );
        // Containers read their contents; an empty array and a function say nothing.
        assert_eq!(
            read(&e, &Shape::Holds("Ref", vec![int()])).ground(),
            Some(con("Ref", vec![Ty::int()]))
        );
        assert_eq!(read(&e, &Shape::Holds("Array", vec![])).ground(), None);
        assert_eq!(read(&e, &Shape::Opaque(Opacity::Function)), Read::Hole);
    }

    #[test]
    fn a_shape_that_says_nothing_or_contradicts_itself_reads_as_a_hole() {
        let e = env();
        // A data type the checker doesn't know, a constructor it doesn't have, a wrong field
        // count.
        assert_eq!(read(&e, &ctor("Nope", 0, vec![])), Read::Hole);
        assert_eq!(read(&e, &ctor("List", 2, vec![])), Read::Hole);
        assert_eq!(read(&e, &ctor("List", 1, vec![int()])), Read::Hole);
        // Elements that clash leave the array's element a hole.
        let clash = Shape::Holds("Array", vec![int(), Shape::Scalar("String")]);
        assert_eq!(
            read(&e, &clash),
            Read::Con("Array".into(), vec![Read::Hole])
        );
        assert_eq!(read(&e, &clash).ground(), None);
        // A clash inside one value is sticky: the third field doesn't undo it.
        let t = ctor("T", 0, vec![int(), Shape::Scalar("String"), int()]);
        assert_eq!(read(&e, &t), Read::Con("T".into(), vec![Read::Hole]));
        // A list of two Ints.
        assert_eq!(
            read(&e, &cons(int(), cons(int(), nil()))).ground(),
            Some(con("List", vec![Ty::int()]))
        );
    }

    #[test]
    fn locals_that_share_a_variable_refine_it_together_and_a_clash_keeps_it_rigid() {
        let e = env();
        let a = Ty::Gen(0);
        let var = |t: &Ty| matches!(t, Ty::Gen(0)).then_some(0);
        // `xs : (List a)` holds Nil, `y : a` holds 3: together a is Int.
        let (n, three) = (nil(), int());
        let s = solve(
            &e,
            &[(con("List", vec![a.clone()]), &n), (a.clone(), &three)],
            1,
            &var,
        );
        assert_eq!(s.reads[0].ground(), Some(Ty::int()));
        assert!(!s.clashed[0]);
        // Two locals that disagree (impossible when the run is well typed).
        let text = Shape::Scalar("String");
        let s = solve(&e, &[(a.clone(), &three), (a.clone(), &text)], 1, &var);
        assert!(s.clashed[0]);
    }

    #[test]
    fn naming_a_shape_renames_its_types_and_hides_unnamed_ones() {
        let s: Shape<u32> = Shape::Ctor {
            ty: 7,
            index: 1,
            fields: vec![Shape::Ctor {
                ty: 8,
                index: 0,
                fields: vec![],
            }],
        };
        let named = s.named(&mut |t: &u32| (*t == 7).then(|| "List".to_string()));
        assert_eq!(
            named,
            Shape::Ctor {
                ty: "List".into(),
                index: 1,
                fields: vec![Shape::Opaque(Opacity::Unknown)],
            }
        );
    }
}
