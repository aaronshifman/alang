//! Lowering a quote body (stage 1) into code-building operations. Stage-1 binders get fresh ids
//! at runtime; splices are ordinary stage-0 code whose values (Code) become children.

use alang_store::{HCore, HPat};

use crate::LowerError;
use crate::builder::FnBuilder;
use crate::ir::*;
use crate::lower::{Bound, DefCtx, Lowerer, constant, mark};

impl Lowerer<'_> {
    pub(crate) fn quote(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        body: &HCore,
    ) -> Result<Var, LowerError> {
        self.code(fb, cx, scope, body)
    }

    fn op(fb: &mut FnBuilder, op: CodeOp, args: Vec<Var>) -> Var {
        fb.emit(Op::Code { op, args })
    }

    fn code(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        e: &HCore,
    ) -> Result<Var, LowerError> {
        Ok(match e {
            HCore::Lit(l) => {
                let v = fb.emit(Op::Const(constant(l)));
                Self::op(fb, CodeOp::Lit, vec![v])
            }
            HCore::Var { index, .. } => {
                let id = self.lookup_var(scope, *index)?;
                Self::op(fb, CodeOp::Var, vec![id])
            }
            HCore::Ref { target, .. } => {
                let k = self.term_code_ref(cx, target)?;
                Self::op(fb, CodeOp::Ref(k), vec![])
            }
            HCore::Builtin { name, .. } => Self::op(fb, CodeOp::Builtin(name.clone()), vec![]),
            HCore::Ctor {
                ty, index, args, ..
            } => {
                let k = self.ctor_code_ref(ty, *index)?;
                let args = args
                    .iter()
                    .map(|a| self.code(fb, cx, scope, a))
                    .collect::<Result<Vec<_>, _>>()?;
                Self::op(fb, CodeOp::Ctor(k), args)
            }
            HCore::App(f, a) => {
                let (f, a) = (self.code(fb, cx, scope, f)?, self.code(fb, cx, scope, a)?);
                Self::op(fb, CodeOp::App, vec![f, a])
            }
            HCore::Lam { body, .. } => {
                let id = Self::op(fb, CodeOp::Fresh, vec![]);
                scope.push(Bound {
                    var: id,
                    site: Binder::NONE,
                    code: None,
                });
                let b = self.code(fb, cx, scope, body);
                scope.pop();
                Self::op(fb, CodeOp::Lam, vec![id, b?])
            }
            HCore::Let { value, body, .. } => {
                let v = self.code(fb, cx, scope, value)?;
                let id = Self::op(fb, CodeOp::Fresh, vec![]);
                scope.push(Bound {
                    var: id,
                    site: Binder::NONE,
                    code: None,
                });
                let b = self.code(fb, cx, scope, body);
                scope.pop();
                Self::op(fb, CodeOp::Let, vec![id, v, b?])
            }
            HCore::If(c, t, f) => {
                let c = self.code(fb, cx, scope, c)?;
                let t = self.code(fb, cx, scope, t)?;
                let f = self.code(fb, cx, scope, f)?;
                Self::op(fb, CodeOp::If, vec![c, t, f])
            }
            HCore::Match { scrut, arms, .. } => {
                let mut args = vec![self.code(fb, cx, scope, scrut)?];
                for (p, b) in arms {
                    let mark = scope.len();
                    let arm = self
                        .pattern(fb, scope, p)
                        .and_then(|pat| Ok((pat, self.code(fb, cx, scope, b)?)));
                    scope.truncate(mark);
                    let (pat, body) = arm?;
                    args.push(pat);
                    args.push(body);
                }
                Self::op(fb, CodeOp::Match, args)
            }
            // Back to stage 0: the spliced expression's value is a Code. The splice is
            // evaluated (and marked) here; the quoted nodes around it are data, never marked.
            HCore::Splice(inner) => {
                mark(fb, cx, e);
                self.value(fb, cx, scope, inner)?
            }
            HCore::Quote(_) => {
                return Err(LowerError::Unsupported {
                    what: "nested quotation",
                    def: cx.name.clone(),
                });
            }
            // Pending user decision Q1: `Code` has no handlers yet.
            HCore::Op { .. } | HCore::Handle { .. } => {
                return Err(LowerError::Unsupported {
                    what: "`handle` or an effect operation inside `quote`",
                    def: cx.name.clone(),
                });
            }
            // The checker refuses holes inside `quote` (TH1, `type.hole_in_quote`).
            HCore::Hole { .. } => {
                return Err(LowerError::Internal(format!(
                    "a hole inside `quote` in `{}`",
                    cx.name
                )));
            }
            // Permanent (LR1, spec §6 AM3): `Code` has no recursive binding form.
            HCore::LetRec { .. } => {
                return Err(LowerError::Unsupported {
                    what: "`letrec` inside `quote`",
                    def: cx.name.clone(),
                });
            }
        })
    }

    /// Builds a pattern's code, pushing a fresh id for each binder, left to right.
    fn pattern(
        &mut self,
        fb: &mut FnBuilder,
        scope: &mut Vec<Bound>,
        p: &HPat,
    ) -> Result<Var, LowerError> {
        Ok(match p {
            HPat::Wild => Self::op(fb, CodeOp::PWild, vec![]),
            HPat::Bind => {
                let id = Self::op(fb, CodeOp::Fresh, vec![]);
                scope.push(Bound {
                    var: id,
                    site: Binder::NONE,
                    code: None,
                });
                Self::op(fb, CodeOp::PBind, vec![id])
            }
            HPat::Lit(l) => {
                let v = fb.emit(Op::Const(constant(l)));
                Self::op(fb, CodeOp::PLit, vec![v])
            }
            HPat::Ctor { ty, index, fields } => {
                let k = self.ctor_code_ref(ty, *index)?;
                let subs = fields
                    .iter()
                    .map(|f| self.pattern(fb, scope, f))
                    .collect::<Result<Vec<_>, _>>()?;
                Self::op(fb, CodeOp::PCtor(k), subs)
            }
        })
    }
}
