//! One property, lowered once, run against inputs in a fresh interpreter heap per trial.

use std::collections::HashMap;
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

/// A data type or a definition, as `(group, index)`.
pub(crate) type MemberKey = (Hash, u32);

/// A constructor id in a program's table, by data type and the environment's constructor name.
pub(crate) type CtorIds = HashMap<(MemberKey, String), u32>;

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

/// What a harness is lowered with beyond its property: the data groups its inputs can hold,
/// and the generate-via types they are built through, as (type name, generate-via name), both
/// the environment's (A2).
#[derive(Clone, Debug, Default)]
pub(crate) struct Extra {
    pub(crate) data: Vec<Hash>,
    pub(crate) vias: Vec<(String, String)>,
}

impl Extra {
    /// Only data groups (inputs that hold no generate-via value).
    pub(crate) fn data(data: Vec<Hash>) -> Extra {
        Extra {
            data,
            vias: Vec::new(),
        }
    }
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
    /// Lowers `prop` (applied to `implementation`, for a spec) with `extra`.
    pub fn new(
        cb: &Codebase,
        cx: &EvalContext,
        prop: MemberRef,
        implementation: Option<MemberRef>,
        extra: &Extra,
        config: &Config,
    ) -> Result<Harness, Vec<Diagnostic>> {
        Harness::from_body(cb, cx, reference(cb, prop)?, implementation, extra, config)
    }

    /// Lowers the property function `body` (applied to `implementation`, for a spec). `body`
    /// must be closed apart from references to other groups.
    ///
    /// The generate-via functions `extra` names are lowered too, so that the harness can
    /// build their values (A2).
    pub fn from_body(
        cb: &Codebase,
        cx: &EvalContext,
        mut body: HCore,
        implementation: Option<MemberRef>,
        extra: &Extra,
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
        // A value carries the names it was generated under: resolve each pair to members.
        let unbound = |what: &str| {
            vec![Diagnostic::new(
                "internal",
                format!("{what} is not bound in the checker's environment"),
            )]
        };
        let mut via_names: Vec<(MemberKey, String, MemberKey)> = Vec::new();
        for (ty, f) in &extra.vias {
            let t = cx
                .resolver()
                .data(ty)
                .ok_or_else(|| unbound(&format!("data type `{ty}`")))?;
            let m = cx
                .resolver()
                .term(f)
                .ok_or_else(|| unbound(&format!("`{ty}`'s generate-via `{f}`")))?;
            via_names.push((t, f.clone(), m));
        }
        let applied: Vec<MemberKey> = via_names.iter().map(|(_, _, f)| *f).collect();
        let prog = prepare_with_data(
            cb,
            cx,
            &entry,
            &extra.data,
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
        let mut by_pos: HashMap<(MemberKey, usize), u32> = HashMap::new();
        let mut seen: HashMap<MemberKey, usize> = HashMap::new();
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

    /// Whether every constructor and generate-via call in `args` is one this harness can
    /// build. A remembered input may name a generate-via the type no longer has.
    pub(crate) fn builds(&self, args: &[Val]) -> bool {
        self.unbuildable(args).is_none()
    }

    /// The first constructor or generate-via call in `args` (its type and name) this harness
    /// cannot build, or `None`.
    pub(crate) fn unbuildable<'a>(&self, args: &'a [Val]) -> Option<((Hash, u32), &'a str)> {
        fn go<'a>(b: &Builders, v: &'a Val) -> Option<((Hash, u32), &'a str)> {
            match v {
                Val::Array(xs) => xs.iter().find_map(|x| go(b, x)),
                Val::Ctor { ty, name, args } => {
                    let key = (*ty, name.clone());
                    if b.ctors.contains_key(&key) || b.vias.contains_key(&key) {
                        args.iter().find_map(|a| go(b, a))
                    } else {
                        Some((*ty, name.as_str()))
                    }
                }
                _ => None,
            }
        }
        args.iter().find_map(|a| go(&self.builders, a))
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
        let build = |inputs: &mut Inputs| build_all(inputs, &self.builders, args);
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

/// The property's inputs `args` as owned words, built in `inputs`' heap. On a fault, the
/// words built so far are released first.
pub(crate) fn build_all(
    inputs: &mut Inputs,
    builders: &Builders,
    args: &[Val],
) -> Result<Vec<Word>, Fault> {
    let mut out = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        match word(inputs, builders, i, a) {
            Ok(w) => out.push(w),
            Err(f) => return Err(release(inputs, &out, f)),
        }
    }
    Ok(out)
}

/// `f`, after releasing the owned words `ws` (or the release's own fault).
fn release(inputs: &mut Inputs, ws: &[Word], f: Fault) -> Fault {
    for &w in ws {
        if let Err(g) = inputs.heap().dec(w) {
            return g;
        }
    }
    f
}

/// The words of `xs`, part of input `input`: all of them, or a fault with none left over.
fn words(
    inputs: &mut Inputs,
    builders: &Builders,
    input: usize,
    xs: &[Val],
) -> Result<Vec<Word>, Fault> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        match word(inputs, builders, input, x) {
            Ok(w) => out.push(w),
            Err(f) => return Err(release(inputs, &out, f)),
        }
    }
    Ok(out)
}

/// `v` (part of input `input`, counted from 0) as an owned word in `inputs`' heap, with
/// constructors numbered by the program's table, and a generate-via value built by calling its
/// function on its representation (A2). A fault inside that function says which input it was
/// building.
fn word(inputs: &mut Inputs, builders: &Builders, input: usize, v: &Val) -> Result<Word, Fault> {
    Ok(match v {
        Val::Unit => Word::UNIT,
        Val::Bool(x) => Word::bool(*x),
        Val::Int(n) => Word::int(*n),
        Val::Char(c) => Word::char(*c),
        Val::Float(x) => inputs.heap().alloc(Obj::Float(*x)),
        Val::Str(s) => inputs.heap().alloc(Obj::Str(s.clone())),
        Val::Bytes(x) => inputs.heap().alloc(Obj::Bytes(x.clone())),
        Val::Array(xs) => {
            let ws = words(inputs, builders, input, xs)?;
            inputs.heap().alloc(Obj::Array(ws))
        }
        Val::Ctor { ty, name, args } => {
            let key = (*ty, name.clone());
            if let Some(&fun) = builders.vias.get(&key) {
                let [r] = args.as_slice() else {
                    return Err(Fault::internal(format!(
                        "generate-via `{name}` takes one argument, got {}",
                        args.len()
                    )));
                };
                let r = word(inputs, builders, input, r)?;
                inputs.apply(fun, r).map_err(|mut f| {
                    // Verdicts go by the code, which stays.
                    f.message =
                        format!("building input {} with `{name}`: {}", input + 1, f.message);
                    f
                })?
            } else if let Some(&id) = builders.ctors.get(&key) {
                if args.is_empty() {
                    Word::ctor(id)
                } else {
                    let fields = words(inputs, builders, input, args)?;
                    inputs.heap().alloc(Obj::Ctor { tag: id, fields })
                }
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
        let h = Harness::new(&cb, &cx, p.member, None, &Extra::default(), &config).unwrap();
        let later = Instant::now() + Duration::from_secs(60);
        // A failing input: `false` while the halt is not requested.
        assert_eq!(h.run(&[Val::Int(99)], later), Trial::Fail(None));
        halt.request();
        assert!(
            matches!(h.run(&[Val::Int(99)], later), Trial::Budget(f) if f.starts_with("eval.cancelled")),
        );
    }

    /// A law over `m.Bag` (built by `m.mk`), with a twin `a.Bag` whose `a.mk` adds one.
    fn twins() -> (Codebase, MemberRef) {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(namespace m)
(def mk (fn (n) (Bag n)))
(def val (fn (x) (match x ((Bag n) n))))
(data Bag (opaque) (generate-via mk) (Bag Int))
(law pos (fn (x) (>= (val x) 0)))",
        )
        .unwrap();
        cb.define(
            "(namespace a)\n(def mk (fn (n) (Bag (+ n 1))))\n(data Bag (opaque) (generate-via mk) (Bag Int))",
        )
        .unwrap();
        let p = cb.props().unwrap().remove(0);
        (cb, p.member)
    }

    fn bag(cx: &EvalContext, name: &str, n: i64) -> Val {
        Val::Ctor {
            ty: cx.resolver().data("m.Bag").unwrap(),
            name: name.into(),
            args: vec![Val::Int(n)],
        }
    }

    /// Twin names (A1.5): every twin's name is generated through the canonical twin's
    /// generate-via (`a.mk`, as `a` ranks first), so the harness builds through it under either
    /// name; an input remembered through `m.mk` is no longer one it builds.
    #[test]
    fn twin_names_build_through_the_canonical_generate_via() {
        let (cb, law) = twins();
        let cx = cb.eval_context().unwrap();
        let ty = |n: &str| alang_types::Ty::Con(n.into(), vec![]);
        let extra = crate::run::extra_data(&cx, &[ty("m.Bag"), ty("a.Bag")]);
        let mut vias = extra.vias.clone();
        vias.sort();
        assert_eq!(
            vias,
            [
                ("a.Bag".to_string(), "a.mk".to_string()),
                ("m.Bag".to_string(), "a.mk".to_string())
            ]
        );
        let h = Harness::new(&cb, &cx, law, None, &extra, &Config::default()).unwrap();
        // One type, one function: the twins share the key.
        assert_eq!(h.builders.vias.len(), 1);
        let later = Instant::now() + Duration::from_secs(60);
        // `a.mk` adds one.
        assert_eq!(h.run(&[bag(&cx, "a.mk", -1)], later), Trial::Pass);
        assert_eq!(h.run(&[bag(&cx, "a.mk", -2)], later), Trial::Fail(None));
        assert!(h.builds(&[bag(&cx, "a.mk", 0)]));
        assert!(!h.builds(&[bag(&cx, "m.mk", 0)]));
        // Wrong arity is named as such.
        let two = Val::Ctor {
            ty: cx.resolver().data("m.Bag").unwrap(),
            name: "a.mk".into(),
            args: vec![Val::Int(1), Val::Int(2)],
        };
        assert_eq!(
            h.run(&[two], later),
            Trial::Fail(Some(
                "internal: generate-via `a.mk` takes one argument, got 2".into()
            ))
        );
    }

    /// A fault while building an input releases every input built before it, and says which
    /// input it was building.
    #[test]
    fn a_builder_fault_releases_the_inputs_built_so_far() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def deep (fn (n) (if (eq n 0) 0 (+ 1 (deep (- n 1))))))
(assume-total deep)
(def mk (fn (s) (Wd (deep (string-length s)))))
(data Wd (generate-via mk) (Wd Int))
(law two (fn (a b) (match a ((Wd n) (match b ((Wd m) (eq n m)))))))",
        )
        .unwrap();
        let cx = cb.eval_context().unwrap();
        let p = cb.props().unwrap().remove(0);
        let wd = alang_types::Ty::Con("Wd".into(), vec![]);
        let extra = crate::run::extra_data(&cx, &[wd.clone(), wd]);
        let config = Config {
            max_depth: 40,
            ..Config::default()
        };
        let h = Harness::new(&cb, &cx, p.member, None, &extra, &config).unwrap();
        let w = |s: &str| Val::Ctor {
            ty: cx.resolver().data("Wd").unwrap(),
            name: "mk".into(),
            args: vec![Val::Str(s.into())],
        };
        // The first input builds; the second overflows the stack inside `mk`.
        let args = [w("ab"), w(&"x".repeat(100))];
        let (r, heap) = run_applied(
            &h.prog,
            &mut CapturedIo::with_limit(0),
            &config,
            &mut alang_interp::Budget::new(&config),
            &|inputs: &mut Inputs| build_all(inputs, &h.builders, &args),
        );
        let f = r.unwrap_err();
        assert_eq!(f.code, "eval.stack_overflow", "{f:?}");
        assert!(
            f.message.starts_with("building input 2 with `mk`: "),
            "{}",
            f.message
        );
        assert!(f.unwound, "{f:?}");
        assert_eq!(heap.live(), 0);
    }
}
