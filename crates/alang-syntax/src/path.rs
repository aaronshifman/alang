//! Paths that locate a node inside a definition, e.g. `eval/body/fn-body/arm[2]/rhs`.

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AstPath(Vec<String>);

impl AstPath {
    pub fn root(name: impl Into<String>) -> Self {
        AstPath(vec![name.into()])
    }

    pub fn child(&self, seg: &str) -> Self {
        let mut segs = self.0.clone();
        segs.push(seg.to_string());
        AstPath(segs)
    }

    pub fn indexed(&self, seg: &str, i: usize) -> Self {
        self.child(&format!("{seg}[{i}]"))
    }

    // Segment names: the single source of truth for path segments. The parser and every later
    // phase build paths through these.

    pub fn body(&self) -> Self {
        self.child("body")
    }

    pub fn ty(&self) -> Self {
        self.child("type")
    }

    pub fn param(&self, i: usize) -> Self {
        self.indexed("param", i)
    }

    pub fn fn_body(&self) -> Self {
        self.child("fn-body")
    }

    pub fn head(&self) -> Self {
        self.child("head")
    }

    pub fn arg(&self, i: usize) -> Self {
        self.indexed("arg", i)
    }

    pub fn bind(&self, i: usize) -> Self {
        self.indexed("bind", i)
    }

    pub fn let_body(&self) -> Self {
        self.child("let-body")
    }

    pub fn cond(&self) -> Self {
        self.child("cond")
    }

    pub fn then_branch(&self) -> Self {
        self.child("then")
    }

    pub fn else_branch(&self) -> Self {
        self.child("else")
    }

    pub fn scrutinee(&self) -> Self {
        self.child("scrutinee")
    }

    pub fn arm(&self, i: usize) -> Self {
        self.indexed("arm", i)
    }

    pub fn pat(&self) -> Self {
        self.child("pat")
    }

    pub fn rhs(&self) -> Self {
        self.child("rhs")
    }

    pub fn ann(&self) -> Self {
        self.child("ann")
    }

    pub fn expr(&self) -> Self {
        self.child("expr")
    }

    pub fn quoted(&self) -> Self {
        self.child("quoted")
    }

    pub fn spliced(&self) -> Self {
        self.child("spliced")
    }

    pub fn field(&self, i: usize) -> Self {
        self.indexed("field", i)
    }

    pub fn ctor(&self, i: usize) -> Self {
        self.indexed("ctor", i)
    }

    pub fn sig(&self) -> Self {
        self.child("sig")
    }

    pub fn result(&self) -> Self {
        self.child("result")
    }

    pub fn var(&self, i: usize) -> Self {
        self.indexed("var", i)
    }

    /// The body of a `handle`.
    pub fn handled(&self) -> Self {
        self.child("handled")
    }

    /// Operation clause `i` of a `handle`. Its binders are `clause[i]/param[j]`, with the
    /// resumption last.
    pub fn clause(&self, i: usize) -> Self {
        self.indexed("clause", i)
    }

    /// The body of a handler clause (an operation clause or the return clause).
    pub fn clause_body(&self) -> Self {
        self.child("clause-body")
    }

    /// The return clause of a `handle`; its binder is `return/param[0]`.
    pub fn ret(&self) -> Self {
        self.child("return")
    }

    /// Operation `i` of an effect declaration; its type is `op[i]/sig`.
    pub fn op(&self, i: usize) -> Self {
        self.indexed("op", i)
    }

    /// Law row `i` of an effect declaration (V8); its body's paths are rooted at `EFFECT/LAW`.
    pub fn law(&self, i: usize) -> Self {
        self.indexed("law", i)
    }
}

impl fmt::Display for AstPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("/"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn displays_segments_joined_by_slash() {
        let p = AstPath::root("eval")
            .child("body")
            .child("fn-body")
            .indexed("arm", 2)
            .child("rhs");
        assert_eq!(p.to_string(), "eval/body/fn-body/arm[2]/rhs");
    }

    #[test]
    fn segment_helpers_spell_the_documented_segments() {
        let p = AstPath::root("d")
            .body()
            .ty()
            .param(0)
            .fn_body()
            .head()
            .arg(1)
            .bind(2)
            .let_body()
            .cond()
            .then_branch()
            .else_branch()
            .scrutinee()
            .arm(3)
            .pat()
            .rhs()
            .ann()
            .expr()
            .quoted()
            .spliced()
            .field(4)
            .ctor(5)
            .sig()
            .result()
            .var(6)
            .handled()
            .clause(7)
            .clause_body()
            .ret()
            .op(8)
            .law(9);
        assert_eq!(
            p.to_string(),
            "d/body/type/param[0]/fn-body/head/arg[1]/bind[2]/let-body/cond/then/else/scrutinee/\
             arm[3]/pat/rhs/ann/expr/quoted/spliced/field[4]/ctor[5]/sig/result/var[6]/handled/\
             clause[7]/clause-body/return/op[8]/law[9]"
        );
    }

    #[test]
    fn child_does_not_mutate_parent() {
        let p = AstPath::root("f");
        let _ = p.child("body");
        assert_eq!(p.to_string(), "f");
    }
}
