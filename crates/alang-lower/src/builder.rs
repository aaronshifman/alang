//! Building one Low IR function: fresh variables, blocks and their terminators.

use alang_store::Hash;

use crate::LowerError;
use crate::ir::*;

pub(crate) struct FnBuilder {
    name: String,
    def: String,
    origin: Option<(Hash, u32)>,
    params: Vec<Var>,
    vars: u32,
    blocks: Vec<Block>,
    done: Vec<bool>,
    cur: BlockId,
}

impl FnBuilder {
    pub fn new(name: &str, def: &str, origin: Option<(Hash, u32)>) -> Self {
        FnBuilder {
            name: name.to_string(),
            def: def.to_string(),
            origin,
            params: Vec::new(),
            vars: 0,
            blocks: vec![Block {
                params: vec![],
                stmts: vec![],
                term: Term::Unreachable,
            }],
            done: vec![false],
            cur: 0,
        }
    }

    pub fn fresh(&mut self) -> Var {
        self.vars += 1;
        self.vars - 1
    }

    /// Adds a function parameter.
    pub fn param(&mut self) -> Var {
        let v = self.fresh();
        self.params.push(v);
        v
    }

    /// A new block with `n` parameters (it is not entered).
    pub fn block(&mut self, n: usize) -> (BlockId, Vec<Var>) {
        let params: Vec<Var> = (0..n).map(|_| self.fresh()).collect();
        self.blocks.push(Block {
            params: params.clone(),
            stmts: vec![],
            term: Term::Unreachable,
        });
        self.done.push(false);
        ((self.blocks.len() - 1) as BlockId, params)
    }

    pub fn switch_to(&mut self, b: BlockId) {
        self.cur = b;
    }

    /// Appends `let v = op` to the current block.
    pub fn emit(&mut self, op: Op) -> Var {
        assert!(
            !self.done[self.cur as usize],
            "emitting into a terminated block"
        );
        let v = self.fresh();
        self.blocks[self.cur as usize].stmts.push(Stmt::Let(v, op));
        v
    }

    pub fn terminate(&mut self, t: Term) {
        let c = self.cur as usize;
        assert!(!self.done[c], "block {c} terminated twice");
        self.blocks[c].term = t;
        self.done[c] = true;
    }

    pub fn finish(self) -> Result<Fun, LowerError> {
        if let Some(b) = self.done.iter().position(|d| !d) {
            return Err(LowerError::Internal(format!(
                "block {b} of `{}` has no terminator",
                self.name
            )));
        }
        Ok(Fun {
            name: self.name,
            def: self.def,
            params: self.params,
            blocks: self.blocks,
            vars: self.vars,
            origin: self.origin,
        })
    }
}
