//! Generated values: plain trees, independent of any heap. They are what is generated, shrunk,
//! remembered (as JSON) and shown (as alang source).

use alang_store::Hash;
use alang_syntax::{INT_MAX, INT_MIN, Sexpr};
use serde_json::{Value, json};

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    Char(char),
    Str(String),
    Bytes(Vec<u8>),
    Array(Vec<Val>),
    /// A constructor of the data type `ty` (group, member), by name.
    Ctor {
        ty: (Hash, u32),
        name: String,
        args: Vec<Val>,
    },
}

impl Val {
    /// The value as `show` prints it: valid source (`#nan`, `#inf` and `#-inf` included),
    /// except `(array …)`, which is not a literal.
    pub fn source(&self) -> String {
        let list = |head: &str, xs: &[Val]| {
            let mut s = format!("({head}");
            for x in xs {
                s.push(' ');
                s.push_str(&x.source());
            }
            s.push(')');
            s
        };
        match self {
            Val::Unit => "unit".into(),
            Val::Bool(b) => if *b { "true" } else { "false" }.into(),
            Val::Int(n) => n.to_string(),
            Val::Float(x) => alang_interp::structural::float_text(*x),
            Val::Char(c) => Sexpr::Char(*c).to_string(),
            Val::Str(s) => Sexpr::Str(s.clone()).to_string(),
            Val::Bytes(b) => alang_syntax::bytes_text(b),
            Val::Array(xs) => list("array", xs),
            Val::Ctor { name, args, .. } => list(name, args),
        }
    }

    pub fn to_json(&self) -> Value {
        match self {
            Val::Unit => json!({ "unit": null }),
            Val::Bool(b) => json!({ "bool": b }),
            Val::Int(n) => json!({ "int": n }),
            Val::Float(x) => json!({ "float": x.to_bits() }),
            Val::Char(c) => json!({ "char": c.to_string() }),
            Val::Str(s) => json!({ "str": s }),
            Val::Bytes(b) => json!({ "bytes": hex(b) }),
            Val::Array(xs) => json!({ "array": xs.iter().map(Val::to_json).collect::<Vec<_>>() }),
            Val::Ctor { ty, name, args } => json!({
                "ctor": name,
                "ty": ty.0.to_string(),
                "member": ty.1,
                "args": args.iter().map(Val::to_json).collect::<Vec<_>>(),
            }),
        }
    }

    pub fn from_json(v: &Value) -> Option<Val> {
        let many = |x: &Value| {
            x.as_array()?
                .iter()
                .map(Val::from_json)
                .collect::<Option<Vec<_>>>()
        };
        if let Some(name) = v.get("ctor") {
            let ty = (
                Hash::from_hex(v.get("ty")?.as_str()?)?,
                u32::try_from(v.get("member")?.as_u64()?).ok()?,
            );
            return Some(Val::Ctor {
                ty,
                name: name.as_str()?.to_string(),
                args: many(v.get("args")?)?,
            });
        }
        if v.get("unit").is_some() {
            return Some(Val::Unit);
        }
        if let Some(b) = v.get("bool") {
            return b.as_bool().map(Val::Bool);
        }
        if let Some(n) = v.get("int") {
            return n
                .as_i64()
                .filter(|n| (INT_MIN..=INT_MAX).contains(n))
                .map(Val::Int);
        }
        if let Some(x) = v.get("float") {
            return x.as_u64().map(|b| Val::Float(f64::from_bits(b)));
        }
        if let Some(c) = v.get("char") {
            let mut cs = c.as_str()?.chars();
            let ch = cs.next()?;
            return cs.next().is_none().then_some(Val::Char(ch));
        }
        if let Some(s) = v.get("str") {
            return s.as_str().map(|s| Val::Str(s.to_string()));
        }
        if let Some(h) = v.get("bytes") {
            return unhex(h.as_str()?).map(Val::Bytes);
        }
        v.get("array").and_then(many).map(Val::Array)
    }
}

fn hex(bs: &[u8]) -> String {
    bs.iter().map(|b| format!("{b:02x}")).collect()
}

/// The bytes `hex` wrote; `None` unless `s` is an even number of hex digits.
fn unhex(s: &str) -> Option<Vec<u8>> {
    if !s.len().is_multiple_of(2) || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).ok())
        .collect()
}

/// A property's inputs as remembered in the codebase.
pub fn args_json(args: &[Val]) -> String {
    Value::Array(args.iter().map(Val::to_json).collect()).to_string()
}

pub fn args_from_json(s: &str) -> Option<Vec<Val>> {
    let v: Value = serde_json::from_str(s).ok()?;
    v.as_array()?.iter().map(Val::from_json).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_round_trip_through_json_and_show_as_literals() {
        for bs in [vec![], vec![0x00, 0xab, 0xff, 0x10]] {
            let v = Val::Bytes(bs);
            assert_eq!(Val::from_json(&v.to_json()), Some(v.clone()));
            let args = args_json(std::slice::from_ref(&v));
            assert_eq!(args_from_json(&args), Some(vec![v]));
        }
        let v = Val::Bytes(vec![0x01, 0xAB]);
        assert_eq!(v.to_json(), json!({ "bytes": "01ab" }));
        assert_eq!(v.source(), "#x\"01ab\"");
        assert_eq!(
            Val::from_json(&json!({ "bytes": "01AB" })),
            Some(Val::Bytes(vec![0x01, 0xab]))
        );
        for bad in [
            json!({ "bytes": "0" }),
            json!({ "bytes": "+1" }),
            json!({ "bytes": "zz" }),
            json!({ "bytes": 5 }),
            json!({ "bytes": "é" }),
        ] {
            assert_eq!(Val::from_json(&bad), None, "{bad}");
        }
    }
}
