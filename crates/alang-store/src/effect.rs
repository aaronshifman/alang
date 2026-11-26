//! Effects in the store (H11): each effect is its own group of one member, hashed under the
//! domain `alang-effect\0`.

use alang_syntax::namespace_of;
use alang_types::EffectInfo;
use rusqlite::Connection;

use crate::batch::HashError;
use crate::convert::{Ctx, relative};
use crate::db::{DbResult, Kind, internal};
use crate::decode::decode_effect;
use crate::encode::encode_effect;
use crate::hash::Hash;
use crate::hir::{HEffect, HOp};
use crate::view::load_bytes;

/// An effect's hashed form. Operation names are relative to the effect's namespace, as
/// constructor names are, so where an effect lives doesn't change its hash.
pub(crate) fn effect_to_hir(ctx: &Ctx, info: &EffectInfo) -> Result<HEffect, HashError> {
    let ns = namespace_of(&info.name);
    let ops = info
        .ops
        .iter()
        .map(|o| {
            Ok(HOp {
                name: relative(ns, &o.name),
                params: ctx.tys(&o.params)?,
                result: ctx.ty(&o.result)?,
            })
        })
        .collect::<Result<Vec<_>, HashError>>()?;
    Ok(HEffect {
        params: info.params.len() as u32,
        ops,
    })
}

/// An effect's hash and group bytes. Its one member is index 0.
pub fn hash_effect(e: &HEffect) -> (Hash, Vec<u8>) {
    let bytes = encode_effect(e);
    (Hash::of(&bytes), bytes)
}

/// A stored effect, verified against its hash.
pub(crate) fn load_effect(conn: &Connection, hash: Hash) -> DbResult<HEffect> {
    let (kind, bytes) = load_bytes(conn, hash)?;
    if kind != Kind::Effect {
        return Err(internal(format!("group {hash} is not an effect")));
    }
    decode_effect(&bytes).map_err(|e| internal(e.0))
}
