//! Decoding of `encode.rs`'s format. Trailing bytes, unknown tags and truncation are errors.

use alang_syntax::Lit;

use alang_types::Labels;

use crate::encode::{
    DATA_DOMAIN, DATA_DOMAIN_V1, EFFECT_DOMAIN, TASK_ROWS_BIT, TERM_DOMAIN, TERM_DOMAIN_V1,
};
use crate::hash::Hash;
use crate::hir::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodeError(pub String);

type R<T> = Result<T, DecodeError>;

/// Maximum nesting of types, patterns and expressions; deeper input is rejected, not recursed into.
const MAX_DEPTH: u32 = 4096;

struct Dec<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: u32,
    /// Decoding a group in the format before effect rows (`…/v1`): two-field arrows, which
    /// become closed empty rows, and no rows or evaluation effects on definitions.
    legacy: bool,
}

impl<'a> Dec<'a> {
    fn take(&mut self, n: usize) -> R<&'a [u8]> {
        let end = self.pos.checked_add(n).filter(|e| *e <= self.bytes.len());
        let Some(end) = end else {
            return Err(DecodeError(format!("truncated at byte {}", self.pos)));
        };
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn u8(&mut self) -> R<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> R<u32> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("4 bytes"),
        ))
    }

    fn u64(&mut self) -> R<u64> {
        Ok(u64::from_le_bytes(
            self.take(8)?.try_into().expect("8 bytes"),
        ))
    }

    fn len(&mut self) -> R<usize> {
        Ok(self.u32()? as usize)
    }

    fn str(&mut self) -> R<String> {
        let n = self.len()?;
        String::from_utf8(self.take(n)?.to_vec()).map_err(|_| DecodeError("invalid UTF-8".into()))
    }

    fn bool(&mut self) -> R<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            t => Err(bad_tag("bool", t)),
        }
    }

    fn hash(&mut self) -> R<Hash> {
        Ok(Hash(self.take(32)?.try_into().expect("32 bytes")))
    }

    fn many<T>(&mut self, f: impl Fn(&mut Self) -> R<T>) -> R<Vec<T>> {
        let n = self.len()?;
        (0..n).map(|_| f(self)).collect()
    }

    fn lit(&mut self) -> R<Lit> {
        Ok(match self.u8()? {
            0 => Lit::Int(self.u64()? as i64),
            1 => Lit::Float(f64::from_bits(self.u64()?)),
            2 => Lit::Str(self.str()?),
            3 => Lit::Char(
                char::from_u32(self.u32()?).ok_or_else(|| DecodeError("invalid char".into()))?,
            ),
            4 => Lit::Bool(self.bool()?),
            5 => Lit::Unit,
            6 => {
                let n = self.len()?;
                Lit::Bytes(self.take(n)?.to_vec())
            }
            t => return Err(bad_tag("literal", t)),
        })
    }

    /// Runs `f` one nesting level deeper, failing past `MAX_DEPTH`.
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_DEPTH {
            return Err(DecodeError("nesting too deep".into()));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn ty_ref(&mut self) -> R<TyRef> {
        Ok(match self.u8()? {
            0 => TyRef::Builtin(self.str()?),
            1 => TyRef::Data {
                group: self.hash()?,
                index: self.u32()?,
            },
            2 => TyRef::Local(self.u32()?),
            t => return Err(bad_tag("type reference", t)),
        })
    }

    fn term_ref(&mut self) -> R<TermRef> {
        Ok(match self.u8()? {
            0 => TermRef::Def {
                group: self.hash()?,
                index: self.u32()?,
            },
            1 => TermRef::Local(self.u32()?),
            t => return Err(bad_tag("term reference", t)),
        })
    }

    fn ty(&mut self) -> R<HTy> {
        self.nested(Self::ty_inner)
    }

    fn ty_inner(&mut self) -> R<HTy> {
        Ok(match self.u8()? {
            0 => HTy::Gen(self.u32()?),
            1 => HTy::Con(self.ty_ref()?, self.many(Self::ty)?),
            2 if self.legacy => HTy::Fun(
                Box::new(self.ty()?),
                Box::new(HTy::Row(vec![], vec![], None)),
                Box::new(self.ty()?),
            ),
            2 => HTy::Fun(
                Box::new(self.ty()?),
                Box::new(self.ty()?),
                Box::new(self.ty()?),
            ),
            tag @ (3 | 5) if !self.legacy => {
                let labels = self.labels()?;
                let user = if tag == 5 {
                    self.user_labels()?
                } else {
                    vec![]
                };
                let tail = match self.u8()? {
                    0 => None,
                    1 => Some(Box::new(self.ty()?)),
                    t => return Err(bad_tag("row tail", t)),
                };
                HTy::Row(labels, user, tail)
            }
            4 if !self.legacy => HTy::RowGen(self.u32()?),
            t => return Err(bad_tag("type", t)),
        })
    }

    /// Effect label names: known, each at most once, in canonical order.
    fn labels(&mut self) -> R<Vec<String>> {
        let names = self.many(Self::str)?;
        let mut set = Labels::EMPTY;
        for n in &names {
            set = set.union(Labels::from_name(n).ok_or_else(|| DecodeError("bad row".into()))?);
        }
        if set.names() != names {
            return Err(DecodeError("bad row".into()));
        }
        Ok(names)
    }

    /// A row's user labels: at least one (else the row is tag 3), sorted by effect hash, each
    /// effect at most once.
    fn user_labels(&mut self) -> R<Vec<HLabel>> {
        let user = self.many(|d| {
            Ok(HLabel {
                effect: d.hash()?,
                args: d.many(Self::ty)?,
            })
        })?;
        if user.is_empty() || user.windows(2).any(|w| w[0].effect >= w[1].effect) {
            return Err(DecodeError("bad row".into()));
        }
        Ok(user)
    }

    fn pat(&mut self) -> R<HPat> {
        self.nested(Self::pat_inner)
    }

    fn pat_inner(&mut self) -> R<HPat> {
        Ok(match self.u8()? {
            0 => HPat::Wild,
            1 => HPat::Bind,
            2 => HPat::Lit(self.lit()?),
            3 => HPat::Ctor {
                ty: self.ty_ref()?,
                index: self.u32()?,
                fields: self.many(Self::pat)?,
            },
            t => return Err(bad_tag("pattern", t)),
        })
    }

    fn core(&mut self) -> R<HCore> {
        self.nested(Self::core_inner)
    }

    fn core_inner(&mut self) -> R<HCore> {
        let b = |d: &mut Self| d.core().map(Box::new);
        Ok(match self.u8()? {
            0 => HCore::Lit(self.lit()?),
            1 => HCore::Var {
                index: self.u32()?,
                inst: self.many(Self::ty)?,
            },
            2 => HCore::Ref {
                target: self.term_ref()?,
                inst: self.many(Self::ty)?,
            },
            3 => HCore::Builtin {
                name: self.str()?,
                inst: self.many(Self::ty)?,
            },
            4 => HCore::Ctor {
                ty: self.ty_ref()?,
                index: self.u32()?,
                inst: self.many(Self::ty)?,
                args: self.many(Self::core)?,
            },
            5 => HCore::App(b(self)?, b(self)?),
            6 => HCore::Lam {
                param_ty: self.ty()?,
                body: b(self)?,
            },
            7 => HCore::Let {
                tparams: self.many(Self::u32)?,
                value: b(self)?,
                body: b(self)?,
            },
            8 => HCore::If(b(self)?, b(self)?, b(self)?),
            9 => HCore::Match {
                scrut: b(self)?,
                scrut_ty: self.ty()?,
                arms: self.many(|d| Ok((d.pat()?, d.core()?)))?,
            },
            10 => HCore::Quote(b(self)?),
            11 => HCore::Splice(b(self)?),
            12 if !self.legacy => HCore::Op {
                effect: self.hash()?,
                index: self.u32()?,
                inst: self.many(Self::ty)?,
            },
            13 if !self.legacy => HCore::Handle {
                effect: self.hash()?,
                inst: self.many(Self::ty)?,
                body: b(self)?,
                clauses: self.many(Self::core)?,
                ret: match self.u8()? {
                    0 => None,
                    1 => Some(b(self)?),
                    t => return Err(bad_tag("return clause", t)),
                },
            },
            t => return Err(bad_tag("expression", t)),
        })
    }

    fn data(&mut self) -> R<HData> {
        let d = self.data_inner()?;
        // Mask bits only for parameters that exist, and every constructor quantifies exactly
        // the row parameters (H10).
        let in_range = d.params >= 32 || d.row_params >> d.params == 0;
        if !in_range
            || d.ctors
                .iter()
                .any(|c| c.row_vars != d.row_params.count_ones())
        {
            return Err(DecodeError("bad row parameters".into()));
        }
        Ok(d)
    }

    fn data_inner(&mut self) -> R<HData> {
        let legacy = self.legacy;
        let params = self.u32()?;
        let row_params = if legacy { 0 } else { self.u32()? };
        // Bit 0: a tag follows; bit 1: options follow (L1, never in the legacy domain).
        let flags = self.u8()?;
        let allowed = if legacy { 1 } else { 3 };
        if flags & !allowed != 0 {
            return Err(bad_tag("data tag", flags));
        }
        let tag = if flags & 1 != 0 {
            Some(self.str()?)
        } else {
            None
        };
        let options = if flags & 2 != 0 {
            let o = self.u8()?;
            if o & !7 != 0 || o == 0 {
                return Err(bad_tag("data options", o));
            }
            HOptions {
                opaque: o & 1 != 0,
                generate_via: if o & 2 != 0 { Some(self.str()?) } else { None },
                canonical_via: if o & 4 != 0 { Some(self.str()?) } else { None },
            }
        } else {
            HOptions::default()
        };
        Ok(HData {
            params,
            row_params,
            tag,
            options,
            ctors: self.many(|d| {
                Ok(HCtor {
                    name: d.str()?,
                    vars: d.u32()?,
                    row_vars: if legacy { 0 } else { d.u32()? },
                    fields: d.many(Self::ty)?,
                    result: d.many(Self::ty)?,
                })
            })?,
        })
    }

    fn flag(&mut self) -> R<(bool, bool)> {
        match self.u8()? {
            t @ 0..=3 => Ok((t & 1 == 1, t & 2 == 2)),
            t => Err(bad_tag("scheme flags", t)),
        }
    }

    fn def(&mut self) -> R<HDef> {
        let (first_order, sendable) = self.many(Self::flag)?.into_iter().unzip();
        let rows = if self.legacy { 0 } else { self.u32()? };
        let (rows, task_rows) = if rows & TASK_ROWS_BIT == 0 {
            (rows, vec![])
        } else {
            let task_rows = self.many(Self::u32)?;
            let rows = rows & !TASK_ROWS_BIT;
            // Sorted, unique, and each a quantified row.
            let bad = task_rows.windows(2).any(|w| w[0] >= w[1])
                || task_rows.last().is_none_or(|j| *j >= rows);
            if bad {
                return Err(DecodeError("bad task rows".into()));
            }
            (rows, task_rows)
        };
        let ty = self.ty()?;
        let tyvars = self.many(Self::bool)?;
        let effects = if self.legacy { vec![] } else { self.labels()? };
        Ok(HDef {
            scheme: HScheme {
                first_order,
                sendable,
                rows,
                task_rows,
                ty,
            },
            tyvars,
            effects,
            body: self.core()?,
        })
    }

    /// Reads the domain string: `current` decodes the current format, `legacy` the format
    /// before effect rows.
    fn domain(&mut self, current: &str, legacy: &str) -> R<()> {
        let got = self.str()?;
        if got == current {
            self.legacy = false;
            Ok(())
        } else if got == legacy {
            self.legacy = true;
            Ok(())
        } else {
            Err(DecodeError(format!(
                "unknown group domain {got} (expected {current})"
            )))
        }
    }

    fn finish<T>(self, v: T) -> R<T> {
        if self.pos == self.bytes.len() {
            Ok(v)
        } else {
            Err(DecodeError(format!(
                "{} trailing bytes",
                self.bytes.len() - self.pos
            )))
        }
    }

    /// An effect has at least one operation, each named once.
    fn effect(&mut self) -> R<HEffect> {
        let e = HEffect {
            params: self.u32()?,
            ops: self.many(|d| {
                Ok(HOp {
                    name: d.str()?,
                    params: d.many(Self::ty)?,
                    result: d.ty()?,
                })
            })?,
        };
        let mut names: Vec<&str> = e.ops.iter().map(|o| o.name.as_str()).collect();
        names.sort_unstable();
        if names.is_empty() || names.windows(2).any(|w| w[0] == w[1]) {
            return Err(DecodeError("bad effect".into()));
        }
        Ok(e)
    }
}

fn bad_tag(what: &str, t: u8) -> DecodeError {
    DecodeError(format!("unknown {what} tag {t}"))
}

/// Inverts `encode_effect`.
pub fn decode_effect(bytes: &[u8]) -> Result<HEffect, DecodeError> {
    let Some(rest) = bytes.strip_prefix(EFFECT_DOMAIN) else {
        return Err(DecodeError("not an effect group".into()));
    };
    let mut d = Dec {
        bytes: rest,
        pos: 0,
        depth: 0,
        legacy: false,
    };
    let v = d.effect()?;
    d.finish(v)
}

pub fn decode_data_group(bytes: &[u8]) -> Result<Vec<HData>, DecodeError> {
    let mut d = Dec {
        bytes,
        pos: 0,
        depth: 0,
        legacy: false,
    };
    d.domain(DATA_DOMAIN, DATA_DOMAIN_V1)?;
    let v = d.many(Dec::data)?;
    d.finish(v)
}

pub fn decode_term_group(bytes: &[u8]) -> Result<Vec<HDef>, DecodeError> {
    let mut d = Dec {
        bytes,
        pos: 0,
        depth: 0,
        legacy: false,
    };
    d.domain(TERM_DOMAIN, TERM_DOMAIN_V1)?;
    let v = d.many(Dec::def)?;
    d.finish(v)
}
