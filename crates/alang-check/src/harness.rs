//! One property, lowered once, run against inputs in a fresh interpreter heap per trial.

use std::collections::HashMap;
use std::time::Instant;

use alang_interp::{
    Budget, CapturedIo, Config, Decoded, Expansions, Fault, Heap, Obj, Outcome, Phase, Word,
    prepare_with_data, run_applied,
};
use alang_lower::Program;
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

pub struct Harness {
    prog: Program,
    ctors: CtorIds,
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
        let prog = prepare_with_data(
            cb,
            cx,
            &entry,
            extra,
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
        Ok(Harness {
            prog,
            ctors,
            config: config.clone(),
        })
    }

    /// The lowered program and its constructor table, for running it elsewhere (replay).
    pub(crate) fn into_parts(self) -> (Program, CtorIds) {
        (self.prog, self.ctors)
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
        let ctors = &self.ctors;
        let build = |heap: &mut Heap| {
            args.iter()
                .map(|a| word(heap, ctors, a))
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

/// `v` as an owned word in `heap`, with constructors numbered by the program's table `ctors`.
pub(crate) fn word(heap: &mut Heap, ctors: &CtorIds, v: &Val) -> Result<Word, Fault> {
    Ok(match v {
        Val::Unit => Word::UNIT,
        Val::Bool(b) => Word::bool(*b),
        Val::Int(n) => Word::int(*n),
        Val::Char(c) => Word::char(*c),
        Val::Float(x) => heap.alloc(Obj::Float(*x)),
        Val::Str(s) => heap.alloc(Obj::Str(s.clone())),
        Val::Bytes(b) => heap.alloc(Obj::Bytes(b.clone())),
        Val::Array(xs) => {
            let ws = xs
                .iter()
                .map(|x| word(heap, ctors, x))
                .collect::<Result<_, _>>()?;
            heap.alloc(Obj::Array(ws))
        }
        Val::Ctor { ty, name, args } => {
            let id = *ctors.get(&(*ty, name.clone())).ok_or_else(|| {
                Fault::internal(format!("constructor `{name}` is not in the program"))
            })?;
            if args.is_empty() {
                Word::ctor(id)
            } else {
                let fields = args
                    .iter()
                    .map(|a| word(heap, ctors, a))
                    .collect::<Result<_, _>>()?;
                heap.alloc(Obj::Ctor { tag: id, fields })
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
