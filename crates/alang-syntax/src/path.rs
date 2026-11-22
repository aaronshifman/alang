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
    fn child_does_not_mutate_parent() {
        let p = AstPath::root("f");
        let _ = p.child("body");
        assert_eq!(p.to_string(), "f");
    }
}
