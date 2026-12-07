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
    /// The node statements emitted now were lowered from.
    node: NodeId,
    binders: Vec<(Var, Binder)>,
    members: Vec<(Var, Binder, FunId)>,
}

impl FnBuilder {
    pub fn new(name: &str, def: &str, origin: Option<(Hash, u32)>) -> Self {
        FnBuilder {
            name: name.to_string(),
            def: def.to_string(),
            origin,
            params: Vec::new(),
            vars: 0,
            blocks: vec![empty_block(vec![])],
            done: vec![false],
            cur: 0,
            node: NO_NODE,
            binders: Vec::new(),
            members: Vec::new(),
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
        self.blocks.push(empty_block(params.clone()));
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
        let b = &mut self.blocks[self.cur as usize];
        b.stmts.push(Stmt::Let(v, op));
        b.origins.push(self.node);
        v
    }

    /// Sets the node statements and terminators are lowered from; returns the previous one.
    pub fn set_origin(&mut self, n: NodeId) -> NodeId {
        std::mem::replace(&mut self.node, n)
    }

    /// Marks that `node` begins evaluating at the current point of the current block (merged
    /// into the last mark when it is the same node at the same point).
    pub fn mark(&mut self, node: NodeId, body: bool) {
        let b = &mut self.blocks[self.cur as usize];
        let pc = b.stmts.len() as u32;
        match b.marks.last_mut() {
            Some(m) if m.pc == pc && m.node == node => m.body |= body,
            _ => b.marks.push(Mark { pc, node, body }),
        }
    }

    /// Records that `v` holds binding site `b` (ignored for `Binder::NONE`-like sites).
    pub fn bind(&mut self, v: Var, b: Binder) {
        if b.node != NO_NODE {
            self.binders.push((v, b));
        }
    }

    /// Records that `v` holds a closure of the `letrec` group of member site `b`, whose
    /// function is `f` (see `Fun::members`).
    pub fn bind_member(&mut self, v: Var, b: Binder, f: FunId) {
        if b.node != NO_NODE {
            self.members.push((v, b, f));
        }
    }

    pub fn terminate(&mut self, t: Term) {
        let c = self.cur as usize;
        assert!(!self.done[c], "block {c} terminated twice");
        self.blocks[c].term = t;
        self.blocks[c].origins.push(self.node);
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
            binders: self.binders,
            members: self.members,
        })
    }
}

/// A block under construction: its origins grow with its statements and terminator.
fn empty_block(params: Vec<Var>) -> Block {
    Block {
        params,
        stmts: vec![],
        term: Term::Unreachable,
        origins: vec![],
        marks: vec![],
    }
}
