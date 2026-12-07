//! Canonical binary encoding of the hashed IR. `decode.rs` inverts it exactly.
//! Integers are little-endian, strings are a `u32` length followed by UTF-8, and every value
//! starts with a one-byte tag.

use alang_syntax::Lit;

use crate::hash::Hash;
use crate::hir::*;

pub(crate) const DATA_DOMAIN: &str = "alang/data-group/v2";
pub(crate) const TERM_DOMAIN: &str = "alang/term-group/v2";
/// An effect's group starts with these raw bytes (not a length-prefixed string), so its hash can
/// never equal a data or term group's (H11).
pub const EFFECT_DOMAIN: &[u8] = b"alang-effect\0";
/// Set in a scheme's `rows` count when a list of task rows follows (H9).
pub(crate) const TASK_ROWS_BIT: u32 = 1 << 31;

pub(crate) struct Enc {
    pub buf: Vec<u8>,
    /// Encode every `Local(i)` as `Local(0)`: the member's shape, independent of group order.
    pub placeholder_locals: bool,
}

impl Enc {
    pub fn new(placeholder_locals: bool) -> Self {
        Enc {
            buf: Vec::new(),
            placeholder_locals,
        }
    }

    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn len(&mut self, n: usize) {
        self.u32(u32::try_from(n).expect("collection too large to encode"));
    }

    pub fn str(&mut self, s: &str) {
        self.len(s.len());
        self.buf.extend_from_slice(s.as_bytes());
    }

    pub fn bool(&mut self, b: bool) {
        self.u8(u8::from(b));
    }

    pub fn hash(&mut self, h: &Hash) {
        self.buf.extend_from_slice(&h.0);
    }

    fn local(&mut self, i: u32) {
        self.u32(if self.placeholder_locals { 0 } else { i });
    }

    pub fn lit(&mut self, l: &Lit) {
        match l {
            Lit::Int(n) => {
                self.u8(0);
                self.buf.extend_from_slice(&n.to_le_bytes());
            }
            Lit::Float(x) => {
                self.u8(1);
                // Every NaN hashes alike (B1 spec §3): the reader only makes `f64::NAN`, but a
                // splice can produce any NaN.
                let bits = if x.is_nan() {
                    f64::NAN.to_bits()
                } else {
                    x.to_bits()
                };
                self.buf.extend_from_slice(&bits.to_le_bytes());
            }
            Lit::Str(s) => {
                self.u8(2);
                self.str(s);
            }
            Lit::Char(c) => {
                self.u8(3);
                self.u32(*c as u32);
            }
            Lit::Bool(b) => {
                self.u8(4);
                self.bool(*b);
            }
            Lit::Unit => self.u8(5),
            Lit::Bytes(b) => {
                self.u8(6);
                self.len(b.len());
                self.buf.extend_from_slice(b);
            }
        }
    }

    pub fn ty_ref(&mut self, r: &TyRef) {
        match r {
            TyRef::Builtin(n) => {
                self.u8(0);
                self.str(n);
            }
            TyRef::Data { group, index } => {
                self.u8(1);
                self.hash(group);
                self.u32(*index);
            }
            TyRef::Local(i) => {
                self.u8(2);
                self.local(*i);
            }
        }
    }

    pub fn term_ref(&mut self, r: &TermRef) {
        match r {
            TermRef::Def { group, index } => {
                self.u8(0);
                self.hash(group);
                self.u32(*index);
            }
            TermRef::Local(i) => {
                self.u8(1);
                self.local(*i);
            }
        }
    }

    pub fn ty(&mut self, t: &HTy) {
        match t {
            HTy::Gen(i) => {
                self.u8(0);
                self.u32(*i);
            }
            HTy::Con(r, args) => {
                self.u8(1);
                self.ty_ref(r);
                self.tys(args);
            }
            HTy::Fun(a, e, r) => {
                self.u8(2);
                self.ty(a);
                self.ty(e);
                self.ty(r);
            }
            HTy::Row(labels, user, tail) => {
                // A row without user labels keeps its old encoding (tag 3); with them, tag 5
                // adds the labels sorted by effect hash (H11).
                self.u8(if user.is_empty() { 3 } else { 5 });
                self.len(labels.len());
                for l in labels {
                    self.str(l);
                }
                if !user.is_empty() {
                    let mut user: Vec<&HLabel> = user.iter().collect();
                    user.sort_by_key(|l| l.effect);
                    self.len(user.len());
                    for l in user {
                        self.hash(&l.effect);
                        self.tys(&l.args);
                    }
                }
                match tail {
                    None => self.u8(0),
                    Some(t) => {
                        self.u8(1);
                        self.ty(t);
                    }
                }
            }
            HTy::RowGen(i) => {
                self.u8(4);
                self.u32(*i);
            }
        }
    }

    pub fn tys(&mut self, ts: &[HTy]) {
        self.len(ts.len());
        for t in ts {
            self.ty(t);
        }
    }

    /// A scheme's per-variable flags, one byte each: bit 0 first-order, bit 1 sendable. Without
    /// sendable variables this is exactly the old one-bool-per-variable encoding, so existing
    /// hashes are unchanged (C2 plan, R1).
    pub fn flags(&mut self, first_order: &[bool], sendable: &[bool]) {
        debug_assert_eq!(first_order.len(), sendable.len());
        self.len(first_order.len());
        for (i, fo) in first_order.iter().enumerate() {
            self.u8(u8::from(*fo) | (u8::from(sendable[i]) << 1));
        }
    }

    pub fn bools(&mut self, bs: &[bool]) {
        self.len(bs.len());
        for b in bs {
            self.bool(*b);
        }
    }

    pub fn pat(&mut self, p: &HPat) {
        match p {
            HPat::Wild => self.u8(0),
            HPat::Bind => self.u8(1),
            HPat::Lit(l) => {
                self.u8(2);
                self.lit(l);
            }
            HPat::Ctor { ty, index, fields } => {
                self.u8(3);
                self.ty_ref(ty);
                self.u32(*index);
                self.len(fields.len());
                for f in fields {
                    self.pat(f);
                }
            }
        }
    }

    pub fn core(&mut self, c: &HCore) {
        match c {
            HCore::Lit(l) => {
                self.u8(0);
                self.lit(l);
            }
            HCore::Var { index, inst } => {
                self.u8(1);
                self.u32(*index);
                self.tys(inst);
            }
            HCore::Ref { target, inst } => {
                self.u8(2);
                self.term_ref(target);
                self.tys(inst);
            }
            HCore::Builtin { name, inst } => {
                self.u8(3);
                self.str(name);
                self.tys(inst);
            }
            HCore::Ctor {
                ty,
                index,
                inst,
                args,
            } => {
                self.u8(4);
                self.ty_ref(ty);
                self.u32(*index);
                self.tys(inst);
                self.len(args.len());
                for a in args {
                    self.core(a);
                }
            }
            HCore::App(f, a) => {
                self.u8(5);
                self.core(f);
                self.core(a);
            }
            HCore::Lam { param_ty, body } => {
                self.u8(6);
                self.ty(param_ty);
                self.core(body);
            }
            HCore::Let {
                tparams,
                value,
                body,
            } => {
                self.u8(7);
                self.len(tparams.len());
                for t in tparams {
                    self.u32(*t);
                }
                self.core(value);
                self.core(body);
            }
            HCore::Hole { name, index } => {
                self.u8(HOLE_TAG);
                self.u32(*index);
                self.bool(name.is_some());
                if let Some(n) = name {
                    self.str(n);
                }
            }
            HCore::LetRec { binds, body } => {
                self.u8(14);
                self.len(binds.len());
                for b in binds {
                    self.len(b.tparams.len());
                    for t in &b.tparams {
                        self.u32(*t);
                    }
                    self.ty(&b.ty);
                    self.core(&b.value);
                }
                self.core(body);
            }
            HCore::If(a, b, c) => {
                self.u8(8);
                self.core(a);
                self.core(b);
                self.core(c);
            }
            HCore::Match {
                scrut,
                scrut_ty,
                arms,
            } => {
                self.u8(9);
                self.core(scrut);
                self.ty(scrut_ty);
                self.len(arms.len());
                for (p, b) in arms {
                    self.pat(p);
                    self.core(b);
                }
            }
            HCore::Quote(e) => {
                self.u8(10);
                self.core(e);
            }
            HCore::Splice(e) => {
                self.u8(11);
                self.core(e);
            }
            HCore::Op {
                effect,
                index,
                inst,
            } => {
                self.u8(12);
                self.hash(effect);
                self.u32(*index);
                self.tys(inst);
            }
            HCore::Handle {
                effect,
                inst,
                body,
                clauses,
                ret,
            } => {
                self.u8(13);
                self.hash(effect);
                self.tys(inst);
                self.core(body);
                self.len(clauses.len());
                for c in clauses {
                    self.core(c);
                }
                match ret {
                    None => self.u8(0),
                    Some(r) => {
                        self.u8(1);
                        self.core(r);
                    }
                }
            }
        }
    }

    pub fn data(&mut self, d: &HData) {
        self.u32(d.params);
        self.u32(d.row_params);
        // Bit 0: an empty type's tag follows; bit 1: options follow (L1). A type without
        // options writes 0 or 1, its old bytes.
        let opts = !d.options.is_empty();
        self.u8(u8::from(d.tag.is_some()) | (u8::from(opts) << 1));
        if let Some(t) = &d.tag {
            self.str(t);
        }
        if opts {
            let o = &d.options;
            self.u8(u8::from(o.opaque)
                | (u8::from(o.generate_via.is_some()) << 1)
                | (u8::from(o.canonical_via.is_some()) << 2));
            for n in [&o.generate_via, &o.canonical_via].into_iter().flatten() {
                self.str(n);
            }
        }
        self.len(d.ctors.len());
        for c in &d.ctors {
            self.str(&c.name);
            self.u32(c.vars);
            self.u32(c.row_vars);
            self.tys(&c.fields);
            self.tys(&c.result);
        }
    }

    pub fn def(&mut self, d: &HDef) {
        self.flags(&d.scheme.first_order, &d.scheme.sendable);
        // Task rows only when there are some, so schemes without them keep their bytes (H9).
        // Sorted and unique, as the decoder requires.
        assert!(
            d.scheme.rows < TASK_ROWS_BIT,
            "too many row variables to encode"
        );
        let mut task_rows = d.scheme.task_rows.clone();
        task_rows.sort_unstable();
        task_rows.dedup();
        if task_rows.is_empty() {
            self.u32(d.scheme.rows);
        } else {
            self.u32(d.scheme.rows | TASK_ROWS_BIT);
            self.len(task_rows.len());
            for j in &task_rows {
                self.u32(*j);
            }
        }
        self.ty(&d.scheme.ty);
        self.bools(&d.tyvars);
        self.len(d.effects.len());
        for l in &d.effects {
            self.str(l);
        }
        self.core(&d.body);
    }

    pub fn effect(&mut self, e: &HEffect) {
        self.u32(e.params);
        self.len(e.ops.len());
        for o in &e.ops {
            self.str(&o.name);
            self.tys(&o.params);
            self.ty(&o.result);
        }
    }
}

/// An effect's group bytes (H11): `EFFECT_DOMAIN`, then the declaration. Its hash is
/// `Hash::of` these bytes, and its one member is index 0.
pub fn encode_effect(e: &HEffect) -> Vec<u8> {
    let mut enc = Enc::new(false);
    enc.buf.extend_from_slice(EFFECT_DOMAIN);
    enc.effect(e);
    enc.buf
}

pub fn encode_data_group(members: &[HData]) -> Vec<u8> {
    let mut e = Enc::new(false);
    e.str(DATA_DOMAIN);
    e.len(members.len());
    for m in members {
        e.data(m);
    }
    e.buf
}

pub fn encode_term_group(members: &[HDef]) -> Vec<u8> {
    let mut e = Enc::new(false);
    e.str(TERM_DOMAIN);
    e.len(members.len());
    for m in members {
        e.def(m);
    }
    e.buf
}

/// A data type's encoding with in-group references collapsed (for canonical ordering).
pub fn encode_data_shape(d: &HData) -> Vec<u8> {
    let mut e = Enc::new(true);
    e.data(d);
    e.buf
}

/// A definition's encoding with in-group references collapsed (for canonical ordering).
pub fn encode_term_shape(d: &HDef) -> Vec<u8> {
    let mut e = Enc::new(true);
    e.def(d);
    e.buf
}
