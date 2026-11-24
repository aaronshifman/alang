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
    Array(Vec<Val>),
    /// A constructor of the data type `ty` (group, member), by name.
    Ctor {
        ty: (Hash, u32),
        name: String,
        args: Vec<Val>,
    },
}

impl Val {
    /// The value as `show` prints it, so `nan`/`inf` and `(array ...)` are not always valid
    /// source.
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
        v.get("array").and_then(many).map(Val::Array)
    }
}

/// A property's inputs as remembered in the codebase.
pub fn args_json(args: &[Val]) -> String {
    Value::Array(args.iter().map(Val::to_json).collect()).to_string()
}

pub fn args_from_json(s: &str) -> Option<Vec<Val>> {
    let v: Value = serde_json::from_str(s).ok()?;
    v.as_array()?.iter().map(Val::from_json).collect()
}
