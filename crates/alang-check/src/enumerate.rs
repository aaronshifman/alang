//! Enumerating every value of a type up to a size, smallest first, for exhaustive checking.
//!
//! Every value has a size (see [`size`]). `layer(t, k)` lists the values of `t` of size exactly
//! `k`, and the scope at `n` is layers `0..=n`. So the scope at `n` contains the scope at `n - 1`,
//! holds no duplicates, and lists smaller values first: the first failing input found is one of
//! the smallest.
//!
//! Which constructors can build a value, and their field types, come from the generator's
//! `Sizes` table ([`Gen::ctors`], [`Gen::finite`]), so enumeration and generation agree on what
//! exists.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::ops::{ControlFlow, Range};
use std::rc::Rc;

use alang_syntax::{INT_MAX, INT_MIN};
use alang_types::{Ty, ints};

use crate::generate::Gen;
use crate::val::Val;

/// The characters strings are enumerated over; a char's size is its index.
pub const ALPHABET: [char; 5] = ['a', 'b', ' ', '0', 'é'];

/// The bytes byte strings are enumerated over; a byte's size is its index.
pub const BYTE_ALPHABET: [u8; 5] = crate::generate::EDGE_BYTES;

/// Every float in a scope, all of size 0.
pub const EDGE_FLOATS: [f64; 7] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    f64::NAN,
    f64::INFINITY,
    f64::NEG_INFINITY,
];

/// The most value nodes (see [`nodes`]) one enumerator builds. Layers grow exponentially, so
/// this bounds memory; a layer that would pass it is not enumerated.
pub const MAX_NODES: usize = 500_000;

/// The most data types on one path through a type's constructors' fields (the length of
/// `last`'s stack, not value nesting). A path through more is taken to have values of every size,
/// which is safe: it never reports a false "complete".
const MAX_DEPTH: usize = 32;

/// Why a layer could not be enumerated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    /// The layer would take the enumerator past its node limit.
    TooBig,
    /// No value of the type can be built, and why.
    Ungeneratable(String),
}

fn char_size(c: char) -> u32 {
    ALPHABET
        .iter()
        .position(|a| *a == c)
        .map_or(u32::MAX, |i| i as u32)
}

fn byte_size(b: u8) -> u32 {
    BYTE_ALPHABET
        .iter()
        .position(|a| *a == b)
        .map_or(u32::MAX, |i| i as u32)
}

fn len32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// One more than the largest of `sizes`, or 0 when there are none.
fn above(sizes: impl Iterator<Item = u32>) -> u32 {
    sizes.map(|s| s.saturating_add(1)).max().unwrap_or(0)
}

/// The size the enumerator gives `v`:
/// - `unit`, booleans and floats: 0;
/// - an int `i`: `|i|`, except `INT_MIN` and `INT_MAX`, which have size 1;
/// - a char: its index in [`ALPHABET`];
/// - a string: the larger of its length and 1 + its largest char's size (0 when empty);
/// - a byte string: likewise, with a byte's size its index in [`BYTE_ALPHABET`];
/// - an array: the larger of its length and 1 + its largest element's size (0 when empty);
/// - a constructor: 1 + its largest field's size (0 without fields).
pub fn size(v: &Val) -> u32 {
    match v {
        Val::Unit | Val::Bool(_) | Val::Float(_) => 0,
        Val::Int(n) if *n == INT_MIN || *n == INT_MAX => 1,
        Val::Int(n) => u32::try_from(n.unsigned_abs()).unwrap_or(u32::MAX),
        Val::Char(c) => char_size(*c),
        Val::Str(s) => above(s.chars().map(char_size)).max(len32(s.chars().count())),
        Val::Bytes(bs) => above(bs.iter().map(|b| byte_size(*b))).max(len32(bs.len())),
        Val::Array(xs) => above(xs.iter().map(size)).max(len32(xs.len())),
        Val::Ctor { args, .. } => above(args.iter().map(size)),
    }
}

/// How many nodes `v` is made of: one per value, scalars included.
pub fn nodes(v: &Val) -> usize {
    1 + match v {
        Val::Array(xs) => xs.iter().map(nodes).sum(),
        Val::Ctor { args, .. } => args.iter().map(nodes).sum(),
        _ => 0,
    }
}

/// A visitor of index tuples; it breaks to stop the walk.
type Visit<'f> = &'f mut dyn FnMut(&[usize]) -> ControlFlow<()>;

/// Every index tuple in the product of `ranges`, the last index varying fastest. With no ranges
/// there is one tuple, the empty one.
fn each_index(ranges: &[Range<usize>], f: Visit) -> ControlFlow<()> {
    if ranges.iter().any(|r| r.is_empty()) {
        return ControlFlow::Continue(());
    }
    let mut ix: Vec<usize> = ranges.iter().map(|r| r.start).collect();
    loop {
        f(&ix)?;
        let mut i = ix.len();
        loop {
            if i == 0 {
                return ControlFlow::Continue(());
            }
            i -= 1;
            ix[i] += 1;
            if ix[i] < ranges[i].end {
                break;
            }
            ix[i] = ranges[i].start;
        }
    }
}

/// The index tuples whose largest component has size exactly `m`, given, for each component, how
/// many of its values are smaller than `m` (`lo`) and how many have size at most `m` (`hi`). They
/// are split by the first component of size `m`, so each tuple comes once. Assumes
/// `lo[i] <= hi[i]` for every component.
fn each_exact(lo: &[usize], hi: &[usize], f: Visit) -> ControlFlow<()> {
    for j in 0..lo.len() {
        let ranges: Vec<Range<usize>> = (0..lo.len())
            .map(|i| match i.cmp(&j) {
                Ordering::Less => 0..lo[i],
                Ordering::Equal => lo[j]..hi[j],
                Ordering::Greater => 0..hi[i],
            })
            .collect();
        each_index(&ranges, f)?;
    }
    ControlFlow::Continue(())
}

/// The values of one type of size at most `m`, as layers, with how many are smaller than `m`.
struct Upto {
    layers: Vec<Rc<Vec<Val>>>,
    lo: usize,
    hi: usize,
}

impl Upto {
    fn flat(&self) -> Vec<&Val> {
        self.layers.iter().flat_map(|l| l.iter()).collect()
    }
}

/// Layers built so far, by (type, size).
type Memo = HashMap<(Ty, u32), Rc<Vec<Val>>>;

/// Enumerates values of the types a generator knows, remembering each layer it builds.
pub struct Enumerator<'g> {
    generator: &'g Gen<'g>,
    memo: RefCell<Memo>,
    made: Cell<usize>,
    /// `last` results, by type.
    lasts: RefCell<HashMap<Ty, Option<u32>>>,
    /// `covered` results, by type.
    covered: RefCell<HashMap<Ty, bool>>,
    /// Set when `covered` hit `MAX_DEPTH`, which makes its answer depend on where it started.
    covered_cut: Cell<bool>,
    /// Set when `last` hit `MAX_DEPTH`, which makes its answer depend on where it started.
    cut: Cell<bool>,
    limit: usize,
}

impl<'g> Enumerator<'g> {
    pub fn new(generator: &'g Gen<'g>) -> Enumerator<'g> {
        Enumerator::with_limit(generator, MAX_NODES)
    }

    /// An enumerator that builds at most `limit` value nodes in all.
    pub fn with_limit(generator: &'g Gen<'g>, limit: usize) -> Enumerator<'g> {
        Enumerator {
            generator,
            memo: RefCell::default(),
            made: Cell::new(0),
            lasts: RefCell::default(),
            covered: RefCell::default(),
            covered_cut: Cell::new(false),
            cut: Cell::new(false),
            limit,
        }
    }

    /// The values of `t` of size exactly `k`, in a fixed order.
    pub fn layer(&self, t: &Ty, k: u32) -> Result<Rc<Vec<Val>>, Stop> {
        let key = (ints(t), k);
        if let Some(v) = self.memo.borrow().get(&key) {
            return Ok(Rc::clone(v));
        }
        let vals = Rc::new(self.build(&key.0, k)?);
        self.memo.borrow_mut().insert(key, Rc::clone(&vals));
        Ok(vals)
    }

    /// Every value of `t` in the scope of size `n`, smallest first.
    pub fn scope(&self, t: &Ty, n: u32) -> Result<Vec<Val>, Stop> {
        let mut out = Vec::new();
        for k in 0..=n {
            out.extend(self.layer(t, k)?.iter().cloned());
        }
        Ok(out)
    }

    /// The size of the largest value of `t` the enumerator lists, or `None` if it lists values
    /// of `t` of every size. Past it no layer of `t` has values; whether those were all the
    /// values of `t` is [`Self::covers`].
    pub fn last_size(&self, t: &Ty) -> Option<u32> {
        self.last(&ints(t), &mut Vec::new())
    }

    /// Whether the values the enumerator lists are every value of `t`: only for finite domains
    /// (`Unit`, `Bool` and data types built from them). Never for `Float` and `Char`, of which
    /// only edge cases and [`ALPHABET`] are listed, nor any type holding them; never for a
    /// data type with a constructor that cannot be generated (one holding a function, say), nor
    /// for arrays, which have values of every size, or, when no element can be generated, only
    /// the empty one listed. Only a run over covered types may claim `complete`.
    pub fn covers(&self, t: &Ty) -> bool {
        self.covered(&ints(t), &mut Vec::new())
    }

    fn covered(&self, t: &Ty, stack: &mut Vec<Ty>) -> bool {
        // Functions are never enumerated.
        let Ty::Con(n, _) = t else { return false };
        match n.as_str() {
            "Unit" | "Bool" => true,
            "Float" | "Char" | "Int" | "String" | "Bytes" | "Array" => false,
            _ => {
                // A cycle means values of every size: not covered by any scope. A path past
                // the depth limit is taken to be one too, which is safe.
                if stack.contains(t) {
                    return false;
                }
                if stack.len() >= MAX_DEPTH {
                    self.covered_cut.set(true);
                    return false;
                }
                if let Some(c) = self.covered.borrow().get(t) {
                    return *c;
                }
                let outer_cut = self.covered_cut.replace(false);
                stack.push(t.clone());
                let c = self.generator.all_usable(t)
                    && self
                        .generator
                        .ctors(t)
                        .iter()
                        .all(|(_, fields)| fields.iter().all(|f| self.covered(f, stack)));
                stack.pop();
                // A `false` from a cycle holds wherever the walk started (the type is on the
                // cycle), so it is kept; one from the depth cut depends on the start, so it is
                // not (as in `last`).
                if c || !self.covered_cut.get() {
                    self.covered.borrow_mut().insert(t.clone(), c);
                }
                self.covered_cut.set(self.covered_cut.get() || outer_cut);
                c
            }
        }
    }

    fn last(&self, t: &Ty, stack: &mut Vec<Ty>) -> Option<u32> {
        let Ty::Con(n, args) = t else {
            // Functions have no values; type variables are `Int` (see `ints`).
            return matches!(t, Ty::Fun(..)).then_some(0);
        };
        match n.as_str() {
            "Unit" | "Bool" | "Float" => Some(0),
            "Char" => Some(len32(ALPHABET.len()) - 1),
            "Int" | "String" | "Bytes" => None,
            "Array" if self.generator.finite(&args[0]) => None,
            "Array" => Some(0),
            _ => {
                // A data type inside itself, through a usable constructor, nests without end.
                if stack.contains(t) {
                    return None;
                }
                if stack.len() >= MAX_DEPTH {
                    self.cut.set(true);
                    return None;
                }
                if let Some(r) = self.lasts.borrow().get(t) {
                    return *r;
                }
                let outer_cut = self.cut.replace(false);
                stack.push(t.clone());
                let mut top = Some(0);
                for (_, fields) in self.generator.ctors(t) {
                    for f in &fields {
                        top = match (top, self.last(f, stack)) {
                            (Some(a), Some(b)) => Some(a.max(b.saturating_add(1))),
                            _ => None,
                        };
                    }
                }
                stack.pop();
                // A `Some` never involved a cycle or the depth cut (both give `None`, which
                // absorbs). A `None` is cached unless the depth cut made it start-dependent.
                if top.is_some() || !self.cut.get() {
                    self.lasts.borrow_mut().insert(t.clone(), top);
                }
                self.cut.set(self.cut.get() || outer_cut);
                top
            }
        }
    }

    /// Counts `n` more nodes against the limit.
    fn take(&self, n: usize) -> Result<(), Stop> {
        let made = self.made.get().saturating_add(n);
        if made > self.limit {
            return Err(Stop::TooBig);
        }
        self.made.set(made);
        Ok(())
    }

    fn upto(&self, t: &Ty, m: u32) -> Result<Upto, Stop> {
        let layers = (0..=m)
            .map(|k| self.layer(t, k))
            .collect::<Result<Vec<_>, _>>()?;
        let hi = layers.iter().map(|l| l.len()).sum();
        let lo = hi - layers[m as usize].len();
        Ok(Upto { layers, lo, hi })
    }

    /// Builds a value with `make` for each index tuple `visit` gives, counting its nodes.
    fn fill(
        &self,
        out: &mut Vec<Val>,
        visit: impl FnOnce(Visit) -> ControlFlow<()>,
        make: &dyn Fn(&[usize]) -> Val,
    ) -> Result<(), Stop> {
        let mut err = None;
        let _ = visit(&mut |ix| {
            let v = make(ix);
            match self.take(nodes(&v)) {
                Ok(()) => {
                    out.push(v);
                    ControlFlow::Continue(())
                }
                Err(e) => {
                    err = Some(e);
                    ControlFlow::Break(())
                }
            }
        });
        err.map_or(Ok(()), Err)
    }

    fn build(&self, t: &Ty, k: u32) -> Result<Vec<Val>, Stop> {
        // `layer` replaced type variables with `Int`, so only functions are not constructors.
        let Ty::Con(n, args) = t else {
            return Err(Stop::Ungeneratable("functions cannot be generated".into()));
        };
        let scalars: Vec<Val> = match n.as_str() {
            "Unit" if k == 0 => vec![Val::Unit],
            "Bool" if k == 0 => vec![Val::Bool(false), Val::Bool(true)],
            "Float" if k == 0 => EDGE_FLOATS.iter().map(|x| Val::Float(*x)).collect(),
            "Unit" | "Bool" | "Float" => Vec::new(),
            "Int" => match k {
                0 => vec![Val::Int(0)],
                1 => [1, -1, INT_MIN, INT_MAX].map(Val::Int).to_vec(),
                _ => vec![Val::Int(i64::from(k)), Val::Int(-i64::from(k))],
            },
            "Char" => ALPHABET
                .get(k as usize)
                .map(|c| vec![Val::Char(*c)])
                .unwrap_or_default(),
            "String" => return self.strings(k),
            "Bytes" => return self.byte_strings(k),
            "Array" => return self.arrays(&args[0], k),
            _ => return self.data(n, t, k),
        };
        self.take(scalars.len())?;
        Ok(scalars)
    }

    /// The strings of size `k`: of length `k` over the chars of size < `k`, or shorter with a
    /// char of size `k - 1`. Shorter strings first, then in alphabet order.
    fn strings(&self, k: u32) -> Result<Vec<Val>, Stop> {
        let make = |ix: &[usize]| Val::Str(ix.iter().map(|&i| ALPHABET[i]).collect());
        self.sequences(k, ALPHABET.len(), &make)
    }

    /// The byte strings of size `k`, as [`Self::strings`] over [`BYTE_ALPHABET`].
    fn byte_strings(&self, k: u32) -> Result<Vec<Val>, Stop> {
        let make = |ix: &[usize]| Val::Bytes(ix.iter().map(|&i| BYTE_ALPHABET[i]).collect());
        self.sequences(k, BYTE_ALPHABET.len(), &make)
    }

    /// The sequences of size `k` over `symbols` symbols, each symbol's size its index: of length
    /// `k` over the symbols of size < `k`, or shorter with a symbol of size `k - 1`. Shorter
    /// sequences first, then in symbol order. `make` builds one from its symbol indices.
    fn sequences(
        &self,
        k: u32,
        symbols: usize,
        make: &dyn Fn(&[usize]) -> Val,
    ) -> Result<Vec<Val>, Stop> {
        let mut out = Vec::new();
        let k = k as usize;
        if k == 0 {
            self.fill(&mut out, |f| f(&[]), make)?;
            return Ok(out);
        }
        let chars = k.min(symbols);
        for len in 1..=k {
            if len == k {
                self.fill(&mut out, |f| each_index(&vec![0..chars; len], f), make)?;
            } else if k <= symbols {
                self.fill(
                    &mut out,
                    |f| each_exact(&vec![k - 1; len], &vec![k; len], f),
                    make,
                )?;
            }
        }
        Ok(out)
    }

    /// The arrays of size `k`: of length `k` with elements of size < `k`, or shorter with an
    /// element of size `k - 1`. Shorter arrays first.
    fn arrays(&self, e: &Ty, k: u32) -> Result<Vec<Val>, Stop> {
        let mut out = Vec::new();
        if k == 0 {
            self.take(1)?;
            out.push(Val::Array(Vec::new()));
            return Ok(out);
        }
        // Elements with no finite value leave only the empty array, as in generation.
        if !self.generator.finite(e) {
            return Ok(out);
        }
        let elems = self.upto(e, k - 1)?;
        let flat = elems.flat();
        let make = |ix: &[usize]| Val::Array(ix.iter().map(|&i| flat[i].clone()).collect());
        let k = k as usize;
        for len in 1..=k {
            if len == k {
                self.fill(&mut out, |f| each_index(&vec![0..elems.hi; len], f), &make)?;
            } else {
                self.fill(
                    &mut out,
                    |f| each_exact(&vec![elems.lo; len], &vec![elems.hi; len], f),
                    &make,
                )?;
            }
        }
        Ok(out)
    }

    /// The values of the data type `t` (named `n`) of size `k`: its nullary constructors at 0;
    /// otherwise each constructor with fields of size < `k`, the largest exactly `k - 1`.
    /// Constructors come in declaration order.
    fn data(&self, n: &str, t: &Ty, k: u32) -> Result<Vec<Val>, Stop> {
        let ty = self
            .generator
            .resolve
            .data(n)
            .ok_or_else(|| Stop::Ungeneratable(format!("unknown data type `{n}`")))?;
        if !self.generator.finite(t) {
            return Err(Stop::Ungeneratable(format!(
                "no value of `{n}` can be generated"
            )));
        }
        let mut out = Vec::new();
        for (c, fields) in self.generator.ctors(t) {
            let name = c.name.clone();
            if fields.is_empty() {
                if k == 0 {
                    self.take(1)?;
                    out.push(Val::Ctor {
                        ty,
                        name,
                        args: Vec::new(),
                    });
                }
                continue;
            }
            if k == 0 {
                continue;
            }
            let ups = fields
                .iter()
                .map(|f| self.upto(f, k - 1))
                .collect::<Result<Vec<_>, _>>()?;
            let flats: Vec<Vec<&Val>> = ups.iter().map(Upto::flat).collect();
            let lo: Vec<usize> = ups.iter().map(|u| u.lo).collect();
            let hi: Vec<usize> = ups.iter().map(|u| u.hi).collect();
            let make = |ix: &[usize]| Val::Ctor {
                ty,
                name: name.clone(),
                args: ix
                    .iter()
                    .enumerate()
                    .map(|(i, &x)| flats[i][x].clone())
                    .collect(),
            };
            self.fill(&mut out, |f| each_exact(&lo, &hi, f), &make)?;
        }
        Ok(out)
    }
}

/// A property's inputs, one value per parameter type, a layer at a time. Layer `n` holds the
/// tuples whose largest component has size exactly `n`, so the scope at `n` is layers `0..=n`.
pub struct Inputs<'e, 'g> {
    en: &'e Enumerator<'g>,
    tys: Vec<Ty>,
    /// The size of the layer `next_layer` visits next.
    n: u32,
    /// Each component's layers so far.
    layers: Vec<Vec<Rc<Vec<Val>>>>,
    /// `ends[i][k]`: how many values of component `i` have size at most `k`.
    ends: Vec<Vec<usize>>,
}

impl<'e, 'g> Inputs<'e, 'g> {
    pub fn new(en: &'e Enumerator<'g>, tys: &[Ty]) -> Inputs<'e, 'g> {
        Inputs {
            en,
            tys: tys.to_vec(),
            n: 0,
            layers: vec![Vec::new(); tys.len()],
            ends: vec![Vec::new(); tys.len()],
        }
    }

    /// Calls `f` on each input of the next layer (sizes 0, 1, 2, … in turn) until `f` breaks,
    /// and returns how the walk ended.
    pub fn next_layer(
        &mut self,
        f: &mut dyn FnMut(&[Val]) -> ControlFlow<()>,
    ) -> Result<ControlFlow<()>, Stop> {
        let n = self.n;
        let fetched = self
            .tys
            .iter()
            .map(|t| self.en.layer(t, n))
            .collect::<Result<Vec<_>, _>>()?;
        self.n += 1;
        for (i, l) in fetched.into_iter().enumerate() {
            let before = self.ends[i].last().copied().unwrap_or(0);
            self.ends[i].push(before + l.len());
            self.layers[i].push(l);
        }
        if self.tys.is_empty() {
            return Ok(if n == 0 {
                f(&[])
            } else {
                ControlFlow::Continue(())
            });
        }
        let k = n as usize;
        let lo: Vec<usize> = self
            .ends
            .iter()
            .map(|e| if k == 0 { 0 } else { e[k - 1] })
            .collect();
        let hi: Vec<usize> = self.ends.iter().map(|e| e[k]).collect();
        let this = &*self;
        let mut args = Vec::with_capacity(this.tys.len());
        Ok(each_exact(&lo, &hi, &mut |ix| {
            args.clear();
            args.extend(ix.iter().enumerate().map(|(i, &x)| this.get(i, x).clone()));
            f(&args)
        }))
    }

    /// Component `i`'s value at index `x` of its scope so far.
    fn get(&self, i: usize, x: usize) -> &Val {
        let k = self.ends[i].partition_point(|&e| e <= x);
        let start = if k == 0 { 0 } else { self.ends[i][k - 1] };
        &self.layers[i][k][x - start]
    }
}

/// Fixtures shared by this crate's unit tests.
#[cfg(test)]
pub(crate) mod fixtures {
    use alang_store::{Hash, Resolve};
    use alang_syntax::parse_program;
    use alang_types::{Env, check_program};

    /// Resolves every data type to one made-up member, so values need no codebase.
    pub struct AnyData;

    impl Resolve for AnyData {
        fn data(&self, _: &str) -> Option<(Hash, u32)> {
            Some((Hash([7; 32]), 0))
        }
        fn term(&self, _: &str) -> Option<(Hash, u32)> {
            None
        }
    }

    pub fn env(src: &str) -> Env {
        check_program(&Env::new(), &parse_program(src).unwrap())
            .unwrap()
            .env
    }

    /// Data types for the tests; `Option` comes from the prelude.
    pub const DATA: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
        (data (Expr t) (Lit : (-> Int (Expr Int))) (BoolLit : (-> Bool (Expr Bool))) \
           (IsZero : (-> (Expr Int) (Expr Bool))))\n\
        (data (Tree a) (Leaf a) (Node (Tree a) (Tree a)))\n\
        (data Ex (ELit Int) (EDo St))\n(data St (Skip) (Seq Ex Ex))\n\
        (data Color (Red) (Green) (Blue))\n\
        (data (Nest a) (NL a) (NN (Nest (Array a))))";
}

#[cfg(test)]
mod tests {
    use super::fixtures::{AnyData, DATA, env};
    use super::*;
    use std::collections::BTreeSet;

    fn list(t: Ty) -> Ty {
        Ty::app("List", vec![t])
    }

    fn option(t: Ty) -> Ty {
        Ty::app("Option", vec![t])
    }

    fn con(n: &str) -> Ty {
        Ty::Con(n.into(), vec![])
    }

    /// The types the invariant tests enumerate.
    fn corpus() -> Vec<Ty> {
        vec![
            Ty::unit(),
            Ty::bool(),
            Ty::int(),
            Ty::char(),
            Ty::string(),
            Ty::bytes(),
            Ty::float(),
            list(Ty::int()),
            list(Ty::string()),
            Ty::app("Array", vec![list(Ty::bool())]),
            option(option(Ty::bool())),
            Ty::app("Tree", vec![Ty::int()]),
            Ty::app("Expr", vec![Ty::int()]),
            Ty::app("Expr", vec![Ty::bool()]),
            con("Ex"),
            con("Color"),
        ]
    }

    fn count(en: &Enumerator, t: &Ty, n: u32) -> usize {
        en.scope(t, n).unwrap().len()
    }

    #[test]
    fn small_counts() {
        let e = env(DATA);
        let tys = [Ty::bool(), option(Ty::bool()), list(Ty::bool())];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        for n in 0..4 {
            assert_eq!(count(&en, &Ty::bool(), n), 2);
        }
        assert_eq!(count(&en, &option(Ty::bool()), 0), 1);
        assert_eq!(count(&en, &option(Ty::bool()), 1), 3);
        // Lists of Bool by length: 2^0 + 2^1 + … + 2^n.
        for n in 0..5u32 {
            let xs = en.scope(&list(Ty::bool()), n).unwrap();
            assert_eq!(xs.len(), (1usize << (n + 1)) - 1, "n = {n}");
            assert!(
                xs.iter()
                    .all(|v| v.source().matches("Cons").count() <= n as usize)
            );
        }
    }

    #[test]
    fn pairs_of_bools_are_one_layer() {
        let e = env(DATA);
        let tys = [Ty::bool(), Ty::bool()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let mut inputs = Inputs::new(&en, &tys);
        let seen = RefCell::new(Vec::new());
        let mut take = |a: &[Val]| {
            seen.borrow_mut().push(a.to_vec());
            ControlFlow::Continue(())
        };
        let _ = inputs.next_layer(&mut take).unwrap();
        assert_eq!(seen.borrow().len(), 4);
        let _ = inputs.next_layer(&mut take).unwrap();
        assert_eq!(seen.borrow().len(), 4);
    }

    #[test]
    fn ints_strings_chars_floats_and_arrays() {
        let e = env(DATA);
        let tys = [Ty::app("Array", vec![Ty::bool()])];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let ints: BTreeSet<i64> = en
            .scope(&Ty::int(), 2)
            .unwrap()
            .into_iter()
            .map(|v| match v {
                Val::Int(n) => n,
                _ => panic!(),
            })
            .collect();
        assert_eq!(ints, BTreeSet::from([-2, -1, 0, 1, 2, INT_MIN, INT_MAX]));
        let chars = en.scope(&Ty::char(), 2).unwrap();
        assert_eq!(chars, vec![Val::Char('a'), Val::Char('b'), Val::Char(' ')]);
        let strs: Vec<String> = en
            .scope(&Ty::string(), 2)
            .unwrap()
            .iter()
            .map(Val::source)
            .collect();
        assert_eq!(
            strs,
            [
                "\"\"", "\"a\"", "\"b\"", "\"aa\"", "\"ab\"", "\"ba\"", "\"bb\""
            ]
        );
        // Byte strings: the same order as strings, over the edge bytes.
        let bytes: Vec<String> = en
            .scope(&Ty::bytes(), 2)
            .unwrap()
            .iter()
            .map(Val::source)
            .collect();
        assert_eq!(
            bytes,
            [
                "#x\"\"",
                "#x\"00\"",
                "#x\"01\"",
                "#x\"0000\"",
                "#x\"0001\"",
                "#x\"0100\"",
                "#x\"0101\""
            ]
        );
        assert_eq!(size(&Val::Bytes(vec![0xff])), 5);
        assert_eq!(size(&Val::Bytes(vec![0x02])), u32::MAX);
        assert_eq!(en.scope(&Ty::float(), 0).unwrap().len(), 7);
        assert_eq!(count(&en, &tys[0], 1), 3);
        assert_eq!(count(&en, &tys[0], 2), 7);
    }

    #[test]
    fn gadt_indices_filter_constructors() {
        let e = env(DATA);
        let t = Ty::app("Expr", vec![Ty::bool()]);
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let en = Enumerator::new(&g);
        let src: Vec<String> = en.scope(&t, 2).unwrap().iter().map(Val::source).collect();
        assert_eq!(src[..2], ["(BoolLit false)", "(BoolLit true)"]);
        assert!(src.contains(&"(IsZero (Lit 0))".to_string()), "{src:?}");
        assert!(src.iter().all(|s| !s.starts_with("(Lit")), "{src:?}");
    }

    #[test]
    fn layers_hold_their_size_and_scopes_grow_without_duplicates() {
        let e = env(DATA);
        let tys = corpus();
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        for t in &tys {
            for k in 0..=3 {
                for v in en.layer(t, k).unwrap().iter() {
                    assert_eq!(size(v), k, "{t:?}: {}", v.source());
                }
            }
            // Compared as text: `Val`'s equality makes NaN differ from itself.
            let mut prev: Vec<String> = Vec::new();
            for n in 0..=3 {
                let cur: Vec<String> = en
                    .scope(t, n)
                    .unwrap()
                    .iter()
                    .map(|v| format!("{v:?}"))
                    .collect();
                assert_eq!(
                    cur[..prev.len()],
                    prev[..],
                    "{t:?}: scope {n} must extend the last"
                );
                let distinct: BTreeSet<&String> = cur.iter().collect();
                assert_eq!(distinct.len(), cur.len(), "{t:?}: duplicates at {n}");
                prev = cur;
            }
        }
    }

    #[test]
    fn last_sizes() {
        let e = env(DATA);
        let tys = corpus();
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        assert_eq!(en.last_size(&Ty::bool()), Some(0));
        assert_eq!(en.last_size(&Ty::char()), Some(4));
        assert_eq!(en.last_size(&con("Color")), Some(0));
        assert_eq!(en.last_size(&option(option(Ty::bool()))), Some(2));
        assert_eq!(en.last_size(&Ty::int()), None);
        assert_eq!(en.last_size(&Ty::bytes()), None);
        assert_eq!(en.last_size(&list(Ty::int())), None);
        assert_eq!(en.last_size(&con("Ex")), None);
        // A finite type has no values past its last size, and some at it.
        for t in &tys {
            if let Some(l) = en.last_size(t) {
                assert!(!en.layer(t, l).unwrap().is_empty(), "{t:?}");
                for k in l + 1..l + 4 {
                    assert!(en.layer(t, k).unwrap().is_empty(), "{t:?} at {k}");
                }
            }
        }
    }

    #[test]
    fn only_finite_domains_are_covered() {
        let e = env(&format!(
            "{DATA}\n(data Fns (NoFn) (AFn (-> Int Int)))\n(data (Wrap a) (W a))"
        ));
        let arr_fun = Ty::app("Array", vec![Ty::fun(Ty::int(), Ty::int())]);
        let wrap = |t: Ty| Ty::app("Wrap", vec![t]);
        let covered = [
            Ty::unit(),
            Ty::bool(),
            con("Color"),
            option(option(Ty::bool())),
            wrap(Ty::bool()),
        ];
        let partial = [
            Ty::float(),
            Ty::char(),
            option(Ty::char()),
            wrap(Ty::float()),
            option(wrap(Ty::char())),
            // `AFn` holds a function, which is never enumerated.
            con("Fns"),
            // Only the empty array is enumerated, but arrays of functions are not only that.
            arr_fun,
        ];
        let tys: Vec<Ty> = covered.iter().chain(&partial).cloned().collect();
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        for t in &covered {
            assert!(en.last_size(t).is_some(), "{t:?}");
            assert!(en.covers(t), "{t:?} lists every value");
        }
        for t in &partial {
            assert!(en.last_size(t).is_some(), "{t:?} has a last size");
            assert!(!en.covers(t), "{t:?} does not list every value");
        }
        // Infinite domains are never covered either.
        for t in [Ty::int(), Ty::string(), list(Ty::bool())] {
            assert!(!en.covers(&t), "{t:?}");
        }
    }

    /// A type first reached past the depth limit is not marked uncovered for good: asked as a
    /// root, its own path is short enough.
    #[test]
    fn covers_does_not_keep_an_answer_cut_by_the_depth_limit() {
        let mut src = String::new();
        for i in 0..40 {
            src += &format!("(data D{i} (M{i} D{}))\n", i + 1);
        }
        src += "(data D40 (Z))";
        let e = env(&src);
        let tys = [con("D0"), con("D20")];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        assert!(
            !en.covers(&con("D0")),
            "past the limit is taken as uncovered"
        );
        assert!(en.covers(&con("D20")));
    }

    #[test]
    fn covers_is_fast_on_a_deep_wide_type_graph() {
        let mut src = String::new();
        for i in 0..24 {
            src += &format!("(data D{i} (M{i} D{} D{} D{}))\n", i + 1, i + 1, i + 1);
        }
        src += "(data D24 (Z))";
        let e = env(&src);
        let t = con("D0");
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let en = Enumerator::new(&g);
        assert!(en.covers(&t));
    }

    #[test]
    fn last_size_is_fast_on_a_deep_wide_type_graph() {
        let mut src = String::new();
        for i in 0..16 {
            src += &format!("(data D{i} (M{i} D{} D{} D{}))\n", i + 1, i + 1, i + 1);
        }
        src += "(data D16 (Z))";
        let e = env(&src);
        let t = con("D0");
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let en = Enumerator::new(&g);
        assert_eq!(en.last_size(&t), Some(16));
        assert_eq!(en.last_size(&con("D8")), Some(8));
    }

    #[test]
    fn last_size_of_arrays_of_functions_and_polymorphic_recursion() {
        let e = env(DATA);
        let arr_fun = Ty::app("Array", vec![Ty::fun(Ty::int(), Ty::int())]);
        let nest = Ty::app("Nest", vec![Ty::bool()]);
        let tys = [arr_fun.clone(), nest.clone()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        assert_eq!(en.last_size(&arr_fun), Some(0));
        assert_eq!(en.last_size(&nest), None);
    }

    #[test]
    fn inputs_walk_the_product_by_layers() {
        let e = env(DATA);
        let tys = [Ty::bool(), Ty::int()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let mut inputs = Inputs::new(&en, &tys);
        let mut all: Vec<String> = Vec::new();
        for n in 0..=3u32 {
            let mut layer = Vec::new();
            let r = inputs.next_layer(&mut |a| {
                layer.push(a.to_vec());
                ControlFlow::Continue(())
            });
            assert!(r.is_ok());
            for a in &layer {
                assert_eq!(a.iter().map(size).max(), Some(n), "{a:?}");
            }
            all.extend(layer.iter().map(|a| format!("{a:?}")));
            let expect = count(&en, &Ty::bool(), n) * count(&en, &Ty::int(), n);
            assert_eq!(all.len(), expect, "n = {n}");
            let distinct: BTreeSet<&String> = all.iter().collect();
            assert_eq!(distinct.len(), all.len(), "duplicates at {n}");
        }
    }

    #[test]
    fn a_non_regular_type_terminates_and_stays_consistent() {
        // Each `PN` nests a larger instance: (P a) holds (P (Pair2 a a)), then
        // (P (Pair2 (Pair2 a a) (Pair2 a a))), and so on.
        let e = env("(data (Pair2 a b) (MkPair2 a b))\n(data (P a) (PL a) (PN (P (Pair2 a a))))");
        let t = Ty::app("P", vec![Ty::bool()]);
        let started = std::time::Instant::now();
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let en = Enumerator::new(&g);
        let last = en.last_size(&t);
        let mut prev: Vec<String> = Vec::new();
        for n in 0..=5 {
            match en.scope(&t, n) {
                Ok(vals) => {
                    for v in &vals {
                        assert!(size(v) <= n, "{}", v.source());
                    }
                    let cur: Vec<String> = vals.iter().map(|v| format!("{v:?}")).collect();
                    assert_eq!(
                        cur[..prev.len()],
                        prev[..],
                        "scope {n} must extend the last"
                    );
                    prev = cur;
                }
                // A layer too big to build is a bound, not an error.
                Err(stop) => {
                    assert_eq!(stop, Stop::TooBig);
                    break;
                }
            }
        }
        assert!(prev.iter().any(|v| v.contains("PL")), "{prev:?}");
        // `Sizes` bounds instance size, so the type graph is finite and the scope closes in
        // principle (at 15), but its layers grow doubly exponentially (2, 4, 16, 256, …).
        assert_eq!(last, Some(15));
        assert_eq!(
            (0..=7)
                .map(|k| en.layer(&t, k).unwrap().len())
                .collect::<Vec<_>>(),
            [0, 2, 0, 4, 0, 16, 0, 256]
        );
        assert!(started.elapsed() < std::time::Duration::from_secs(10));
    }

    #[test]
    fn the_node_limit_stops_a_layer() {
        let e = env(DATA);
        let t = list(Ty::bool());
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        // Bool (2 nodes) + Nil (1) + 2 one-element lists (6) + 4 two-element lists (20) = 29.
        let en = Enumerator::with_limit(&g, 50);
        assert_eq!(count(&en, &t, 2), 7);
        assert_eq!(en.layer(&t, 3), Err(Stop::TooBig));
    }

    #[test]
    fn functions_are_ungeneratable() {
        let e = env(DATA);
        let t = Ty::fun(Ty::int(), Ty::int());
        let g = Gen::new(&e, &AnyData, std::slice::from_ref(&t));
        let en = Enumerator::new(&g);
        assert!(matches!(en.layer(&t, 0), Err(Stop::Ungeneratable(_))));
    }
}
