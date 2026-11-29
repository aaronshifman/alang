//! One property, lowered once, run against inputs in a fresh interpreter heap per trial.

use std::collections::{BTreeSet, HashMap};
use std::time::Instant;

use alang_interp::{
    Budget, CapturedIo, Config, Decoded, Expansions, Fault, Inputs, Obj, Outcome, Phase, Word,
    prepare_with_data, run_applied,
};
use alang_lower::{FunId, Program};
use alang_store::{
    Codebase, EvalContext, HCore, HDef, HScheme, HTy, Hash, MemberRef, TermRef, TyRef,
};
use alang_syntax::Diagnostic;

use crate::val::Val;

/// What one run of a property gave.
#[derive(Debug, Clone, PartialEq)]
pub enum Trial {
    Pass,
    /// `false`, or a fault (`code: message`).
    Fail(Option<String>),
    /// Out of steps or time, or cancelled (`code: message`).
    Budget(String),
}

/// A constructor id in a program's table, by data type and the environment's constructor name.
pub(crate) type CtorIds = HashMap<((Hash, u32), String), u32>;

/// A data type or a definition, as `(group, index)`.
type MemberKey = (Hash, u32);

/// A generate-via type's pseudo-constructor (A2), by data type and the environment's name of
/// its generate-via function: the program's applied function that builds such a value.
pub(crate) type ViaIds = HashMap<(MemberKey, String), FunId>;

/// How a harness turns generated values into words: its constructor ids, and the functions it
/// calls for generate-via values.
#[derive(Clone, Default)]
pub(crate) struct Builders {
    pub(crate) ctors: CtorIds,
    pub(crate) vias: ViaIds,
}

pub struct Harness {
    prog: Program,
    builders: Builders,
    config: Config,
}

fn builtin(name: &str) -> HTy {
    HTy::Con(TyRef::Builtin(name.into()), vec![])
}

/// A reference to member `m`, instantiated at `Int` everywhere (Core types are informational).
pub(crate) fn reference(cb: &Codebase, m: MemberRef) -> Result<HCore, Vec<Diagnostic>> {
    let group = cb.term_group(&m.hash).map_err(|d| vec![d])?;
    let def = group
        .get(m.idx as usize)
        .ok_or_else(|| vec![Diagnostic::new("internal", "member index out of range")])?;
    Ok(HCore::Ref {
        target: TermRef::Def {
            group: m.hash,
            index: m.idx,
        },
        inst: vec![builtin("Int"); def.scheme.first_order.len()],
    })
}

impl Harness {
    /// Lowers `prop` (applied to `implementation`, for a spec) with the data groups `extra`.
    pub fn new(
        cb: &Codebase,
        cx: &EvalContext,
        prop: MemberRef,
        implementation: Option<MemberRef>,
        extra: &[Hash],
        config: &Config,
    ) -> Result<Harness, Vec<Diagnostic>> {
        Harness::from_body(cb, cx, reference(cb, prop)?, implementation, extra, config)
    }

    /// Lowers the property function `body` (applied to `implementation`, for a spec). `body`
    /// must be closed apart from references to other groups.
    ///
    /// The generate-via functions of the types in `extra` are lowered too, so that the
    /// harness can build their values (A2).
    pub fn from_body(
        cb: &Codebase,
        cx: &EvalContext,
        mut body: HCore,
        implementation: Option<MemberRef>,
        extra: &[Hash],
        config: &Config,
    ) -> Result<Harness, Vec<Diagnostic>> {
        if let Some(m) = implementation {
            body = HCore::App(Box::new(body), Box::new(reference(cb, m)?));
        }
        let entry = HDef {
            scheme: HScheme {
                first_order: vec![],
                sendable: vec![],
                rows: 0,
                task_rows: vec![],
                ty: builtin("Bool"),
            },
            tyvars: vec![],
            effects: vec![],
            body,
        };
        // Every environment name of a generate-via type in `extra`, with its function: a value
        // carries the name it was generated under.
        let groups: BTreeSet<&Hash> = extra.iter().collect();
        let mut via_names: Vec<(MemberKey, String, MemberKey)> = Vec::new();
        for (name, info) in &cx.env().types {
            let alang_types::TypeInfo::Data(d) = info else {
                continue;
            };
            let (Some(c), Some(ty)) = (d.via_ctor.as_deref(), cx.resolver().data(name)) else {
                continue;
            };
            if !groups.contains(&ty.0) {
                continue;
            }
            let f = cx.resolver().term(&c.name).ok_or_else(|| {
                vec![Diagnostic::new(
                    "internal",
                    format!("`{name}`'s generate-via `{}` is not bound", c.name),
                )]
            })?;
            via_names.push((ty, c.name.clone(), f));
        }
        let applied: Vec<MemberKey> = via_names.iter().map(|(_, _, f)| *f).collect();
        let prog = prepare_with_data(
            cb,
            cx,
            &entry,
            extra,
            &applied,
            Phase::Eval,
            config,
            &mut Budget::new(config),
            &mut CapturedIo::with_limit(0),
            &mut Expansions::default(),
        )?;
        // The program's constructors are named relative to their type's namespace, but values
        // carry the environment's names, so the table goes by (type, position) to get from one
        // to the other: ids within a type follow declaration order.
        let mut by_pos: HashMap<((Hash, u32), usize), u32> = HashMap::new();
        let mut seen: HashMap<(Hash, u32), usize> = HashMap::new();
        for (id, c) in prog.ctors.iter().enumerate() {
            let pos = seen.entry(c.ty).or_insert(0);
            by_pos.insert((c.ty, *pos), id as u32);
            *pos += 1;
        }
        let mut ctors = CtorIds::new();
        for (ty, name, index) in crate::smtval::env_ctors(cx) {
            if let Some(id) = by_pos.get(&(ty, index)) {
                ctors.insert((ty, name.to_string()), *id);
            }
        }
        let mut vias = ViaIds::new();
        for (ty, name, f) in via_names {
            let fun = *prog.applied.get(&f).ok_or_else(|| {
                vec![Diagnostic::new(
                    "internal",
                    format!("generate-via `{name}` was not lowered"),
                )]
            })?;
            vias.insert((ty, name), fun);
        }
        Ok(Harness {
            prog,
            builders: Builders { ctors, vias },
            config: config.clone(),
        })
    }

    /// The lowered program and how to build its inputs, for running it elsewhere (replay).
    pub(crate) fn into_parts(self) -> (Program, Builders) {
        (self.prog, self.builders)
    }

    /// One trial's wall-clock limit (its interpreter config's timeout).
    pub(crate) fn trial_timeout(&self) -> std::time::Duration {
        self.config.timeout
    }

    /// Runs the property on `args`, within its own budget and before `deadline`.
    pub fn run(&self, args: &[Val], deadline: Instant) -> Trial {
        let mut cfg = self.config.clone();
        cfg.timeout = cfg
            .timeout
            .min(deadline.saturating_duration_since(Instant::now()));
        let builders = &self.builders;
        let build = |b: &mut Inputs| {
            args.iter()
                .map(|a| word(b, builders, a))
                .collect::<Result<Vec<_>, Fault>>()
        };
        let (r, _heap) = run_applied(
            &self.prog,
            &mut CapturedIo::with_limit(0),
            &cfg,
            &mut Budget::new(&cfg),
            &build,
        );
        match r {
            Ok(Outcome::Value(w)) => match w.decode() {
                Decoded::Bool(true) => Trial::Pass,
                Decoded::Bool(false) => Trial::Fail(None),
                _ => Trial::Fail(Some("internal: the property did not return a Bool".into())),
            },
            Ok(Outcome::Exited(n)) => {
                Trial::Fail(Some(format!("eval.exit: the property called (exit {n})")))
            }
            // A cancelled run is cut short like a timed-out one: it says nothing about the property.
            Err(f)
                if f.code == "eval.budget_exceeded"
                    || f.code == "eval.timeout"
                    || f.code == "eval.cancelled" =>
            {
                Trial::Budget(format!("{}: {}", f.code, f.message))
            }
            Err(f) => Trial::Fail(Some(format!("{}: {}", f.code, f.message))),
        }
    }
}

/// `v` as an owned word in `b`'s heap, with constructors numbered by the program's table, and a
/// generate-via value built by calling its function on its representation (A2).
pub(crate) fn word(b: &mut Inputs, builders: &Builders, v: &Val) -> Result<Word, Fault> {
    let each = |b: &mut Inputs, xs: &[Val]| -> Result<Vec<Word>, Fault> {
        xs.iter().map(|x| word(b, builders, x)).collect()
    };
    Ok(match v {
        Val::Unit => Word::UNIT,
        Val::Bool(x) => Word::bool(*x),
        Val::Int(n) => Word::int(*n),
        Val::Char(c) => Word::char(*c),
        Val::Float(x) => b.heap().alloc(Obj::Float(*x)),
        Val::Str(s) => b.heap().alloc(Obj::Str(s.clone())),
        Val::Bytes(x) => b.heap().alloc(Obj::Bytes(x.clone())),
        Val::Array(xs) => {
            let ws = each(b, xs)?;
            b.heap().alloc(Obj::Array(ws))
        }
        Val::Ctor { ty, name, args } => {
            let key = (*ty, name.clone());
            if let Some(&id) = builders.ctors.get(&key) {
                if args.is_empty() {
                    Word::ctor(id)
                } else {
                    let fields = each(b, args)?;
                    b.heap().alloc(Obj::Ctor { tag: id, fields })
                }
            } else if let (Some(&fun), [r]) = (builders.vias.get(&key), args.as_slice()) {
                let r = word(b, builders, r)?;
                b.apply(fun, r)?
            } else {
                return Err(Fault::internal(format!(
                    "constructor `{name}` is not in the program"
                )));
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_interp::Halt;
    use std::time::Duration;

    #[test]
    fn a_halted_run_is_cut_short_not_failed() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define("(law small (fn (n) (< n 50)))").unwrap();
        let cx = cb.eval_context().unwrap();
        let p = cb.props().unwrap().remove(0);
        let halt = Halt::new();
        let config = Config {
            halt: Some(halt.clone()),
            ..Config::default()
        };
        let h = Harness::new(&cb, &cx, p.member, None, &[], &config).unwrap();
        let later = Instant::now() + Duration::from_secs(60);
        // A failing input: `false` while the halt is not requested.
        assert_eq!(h.run(&[Val::Int(99)], later), Trial::Fail(None));
        halt.request();
        assert!(
            matches!(h.run(&[Val::Int(99)], later), Trial::Budget(f) if f.starts_with("eval.cancelled")),
        );
    }
}
