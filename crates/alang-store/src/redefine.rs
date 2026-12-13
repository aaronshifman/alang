//! A debug session's redefinition (debugger D2c A15): a new definition checked at the old one's
//! exact type, never stored.

use std::collections::BTreeSet;

use alang_syntax::{AstPath, DefDecl, Diagnostic, Form, TopLevel};
use alang_types::{Scheme, annotation_scheme, letter_name, type_text};

use crate::codebase::{
    Codebase, Prepared, not_found, one, prepare, resolve_update, stored_form, update_mismatch,
};
use crate::context::EvalContext;
use crate::db::{Kind, MemberRef, get_name, internal, names_pointing_to};
use crate::decode::decode_term_group;
use crate::hash::Hash;
use crate::hir::HDef;
use crate::srcmap::{SourceMap, map_of};

/// A definition checked for a debug session's redefinition (D2c A15), never stored.
#[derive(Debug, Clone)]
pub struct Redefinition {
    /// The name as given (the target's current full name).
    pub name: String,
    /// The member the name is bound to now.
    pub old: (Hash, u32),
    /// The new code's member: its own group's hash, index 0.
    pub new: (Hash, u32),
    /// The new group (one member), as `term_group` would give it if stored.
    pub group: Vec<HDef>,
    /// The canonical (resolved) source, as a stored member's: full names, and no annotation
    /// beyond the one written.
    pub source: String,
    /// The new member's source map, named `name` (paths `NAME/body/...`).
    pub map: SourceMap,
    /// Every current term name bound to `old`, sorted (A16: a user definition alpha-equivalent
    /// to a std one shares it).
    pub names: Vec<String>,
    /// The old (= new) type, as `typeof` prints it.
    pub type_text: String,
    /// The source is the stored code again (B9): checked with its siblings as `update` would,
    /// its group hash is `old.0`.
    pub same_as_stored: bool,
}

/// The hint of a redefinition refused for its type.
const TYPE_HINT: &str = "a session's redefinition must keep the type exactly; change the type \
                         with `update` and start a new session";

/// `scheme` printed exactly (every row) with its type variables named by position, so two
/// schemes print alike exactly when they are the same type up to the variables' names
/// (`annotation` puts the quantifiers in a canonical order).
fn canonical(scheme: &Scheme) -> String {
    let mut s = scheme.clone();
    for (i, v) in s.vars.iter_mut().enumerate() {
        v.name = letter_name(i);
    }
    type_text(&s.to_surface_exact())
}

/// `debug.redefine_kind`: `name` is bound, but not to a `def` term (`what` says to what).
fn not_a_term(name: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        "debug.redefine_kind",
        format!("only `def` terms can be redefined in a session; `{name}` is {what}"),
    )
    .at_path(&AstPath::root(name))
    .hint("change it with `update` and start a new session")
}

/// `debug.redefine_type`: `name`'s old type `old` and the new definition's type `new` differ.
/// The types are shown as `typeof` shows them, or exactly (every row) where those agree. It
/// points at the written annotation when `annotated`.
fn wrong_type(name: &str, old: &Scheme, new: &Scheme, annotated: bool) -> Diagnostic {
    let (mut o, mut n) = (type_text(&old.to_surface()), type_text(&new.to_surface()));
    if o == n {
        (o, n) = (
            type_text(&old.to_surface_exact()),
            type_text(&new.to_surface_exact()),
        );
    }
    let path = if annotated {
        AstPath::root(name).ty()
    } else {
        AstPath::root(name)
    };
    Diagnostic::new(
        "debug.redefine_type",
        format!("`{name}` has type {o}; the new definition has type {n}"),
    )
    .at_path(&path)
    .hint(TYPE_HINT)
}

/// What `kind` (not a term) reads as in `not_a_term`.
fn kind_text(kind: Kind) -> &'static str {
    match kind {
        Kind::Data => "a data type",
        Kind::Effect => "an effect",
        Kind::Spec => "a spec row",
        Kind::Law => "a law",
        Kind::Assumption | Kind::Term => "an assumption",
    }
}

impl Codebase {
    /// Checks `source`, a new definition of the current term `name`, for a debug session's
    /// redefinition (D2c B1): resolved as `update` resolves it, checked alone (a recursive
    /// group's siblings are referenced at their stored hashes) at the old member's exact type,
    /// and never stored. An unannotated source is checked at the old type, so a holed or more
    /// general body is accepted; a source that types only at another type is refused with
    /// `debug.redefine_type`, naming both.
    pub fn debug_redefinition(
        &self,
        cx: &EvalContext,
        name: &str,
        source: &str,
    ) -> Result<Redefinition, Vec<Diagnostic>> {
        let conn = &self.conn;
        let Some(old) = get_name(conn, Kind::Term, name).map_err(one)? else {
            for kind in Kind::ALL.into_iter().filter(|k| *k != Kind::Term) {
                if get_name(conn, kind, name).map_err(one)?.is_some() {
                    return Err(one(not_a_term(name, kind_text(kind))));
                }
            }
            return Err(one(not_found(conn, name)));
        };
        let form = resolve_update(conn, name, source)?;
        if form.name() != name {
            return Err(one(update_mismatch(name, form.name())));
        }
        let Form::Top(TopLevel::Def(def)) = form else {
            return Err(one(Diagnostic::new(
                "debug.redefine_kind",
                format!(
                    "only `def` terms can be redefined in a session; the source for `{name}` \
                     is not a `def`"
                ),
            )
            .at_path(&AstPath::root(name))
            .hint("give a (def …) form for it")));
        };
        let old_defs = self.term_group(&old.hash).map_err(one)?;
        let scheme = old_defs
            .get(old.idx as usize)
            .and_then(|d| cx.scheme_of(d, old.hash))
            .ok_or_else(|| one(internal(format!("`{name}`'s stored type does not load"))))?;
        let annotated = def.ann.is_some();
        // An unannotated source is checked at the old scheme, as `checkable` checks a stored
        // member (`probe.rs`).
        let mut checked = def.clone();
        if !annotated {
            checked.ann = Some(scheme.to_surface_exact());
        }
        let p = match self
            .rolled_back(|c| prepare(c, vec![TopLevel::Def(checked.clone())]))
            .map_err(one)?
        {
            Ok(p) => p,
            Err(ds) => return Err(self.why_not(cx, name, &def, &scheme, ds)),
        };
        let (new, group) = new_member(&p, name)?;
        // A written annotation that typed: its type must be the old one exactly.
        if annotated {
            let s = new_scheme(cx, new, &group)?;
            if canonical(&s) != canonical(&scheme) {
                return Err(one(wrong_type(name, &scheme, &s, true)));
            }
        }
        let same_as_stored = new.0 == old.hash || self.same_group(name, old, &def, annotated)?;
        // Printed as a stored member's source is (`Prepared::source_of`).
        let source = TopLevel::Def(def).to_sexpr().to_string();
        let map = map_of(self, Kind::Term, name, &source, &group[new.1 as usize]).map_err(one)?;
        let names = names_pointing_to(conn, Kind::Term, &old.hash)
            .map_err(one)?
            .into_iter()
            .filter(|(_, m)| *m == old)
            .map(|(n, _)| n)
            .collect();
        Ok(Redefinition {
            name: name.to_string(),
            old: (old.hash, old.idx),
            new,
            group,
            source,
            map,
            names,
            type_text: type_text(&scheme.to_surface()),
            same_as_stored,
        })
    }

    /// Why `def` (as written) did not check at the old type `scheme`, given the check's errors
    /// `ds`: `debug.redefine_type` when it types at another type (its annotation's, when it
    /// has one), else `ds`, the source's own errors.
    fn why_not(
        &self,
        cx: &EvalContext,
        name: &str,
        def: &DefDecl,
        scheme: &Scheme,
        ds: Vec<Diagnostic>,
    ) -> Vec<Diagnostic> {
        if let Some(ann) = &def.ann {
            let path = AstPath::root(name).ty();
            return match annotation_scheme(cx.env(), ann, &path) {
                Ok(s) if canonical(&s) != canonical(scheme) => {
                    vec![wrong_type(name, scheme, &s, true)]
                }
                _ => ds,
            };
        }
        // Without the old type: does it type at all, and at what?
        let p = match self.rolled_back(|c| prepare(c, vec![TopLevel::Def(def.clone())])) {
            Ok(Ok(p)) => p,
            Ok(Err(own)) => return own,
            Err(d) => return vec![d],
        };
        match new_member(&p, name).and_then(|(new, group)| new_scheme(cx, new, &group)) {
            // At the old type after all: the check's own errors say why it failed there.
            Ok(s) if canonical(&s) == canonical(scheme) => ds,
            Ok(s) => vec![wrong_type(name, scheme, &s, false)],
            Err(e) => e,
        }
    }

    /// Whether `def`, `name`'s new form as written, checked with its stored recursive siblings
    /// as `update` checks it, makes `old`'s group again (false when that check fails). The
    /// stored group was checked from forms as written, and an annotation added for the check
    /// at the old type can change the group's hash (a recursive group's typing); `alone` says
    /// the caller's check of the form was as written and alone, so already decided it.
    fn same_group(
        &self,
        name: &str,
        old: MemberRef,
        def: &DefDecl,
        alone: bool,
    ) -> Result<bool, Vec<Diagnostic>> {
        // One sibling member per form, though it may have several names.
        let mut seen = BTreeSet::new();
        let siblings: Vec<String> = names_pointing_to(&self.conn, Kind::Term, &old.hash)
            .map_err(one)?
            .into_iter()
            .filter(|(_, m)| m.idx != old.idx && seen.insert(m.idx))
            .map(|(n, _)| n)
            .collect();
        if siblings.is_empty() && alone {
            return Ok(false);
        }
        let hash = self
            .rolled_back(|c| {
                let mut forms = vec![TopLevel::Def(def.clone())];
                for s in &siblings {
                    // A sibling whose source does not load cannot be compared: not the same.
                    forms.push(stored_form(c, Kind::Term, s).ok()?);
                }
                prepare(c, forms)
                    .ok()
                    .map(|p| p.new_ref(Kind::Term, name).hash)
            })
            .map_err(one)?;
        Ok(hash == Some(old.hash))
    }
}

/// A member, `(group hash, index)`, with its group.
type Member = ((Hash, u32), Vec<HDef>);

/// The member `p` binds `name` to, with its group as `term_group` would load it.
fn new_member(p: &Prepared, name: &str) -> Result<Member, Vec<Diagnostic>> {
    let new = p.new_ref(Kind::Term, name);
    let g = p
        .batch
        .term_groups
        .iter()
        .find(|g| g.hash == new.hash)
        .ok_or_else(|| one(internal("the redefinition's group is not in its batch")))?;
    let group = decode_term_group(&g.bytes).map_err(|e| {
        one(internal(format!(
            "the redefinition's group does not decode: {}",
            e.0
        )))
    })?;
    Ok(((new.hash, new.idx), group))
}

/// The scheme of member `new` of `group`, as `cx` names its types.
fn new_scheme(
    cx: &EvalContext,
    new: (Hash, u32),
    group: &[HDef],
) -> Result<Scheme, Vec<Diagnostic>> {
    group
        .get(new.1 as usize)
        .and_then(|d| cx.scheme_of(d, new.0))
        .ok_or_else(|| one(internal("the redefinition's type does not load")))
}

#[cfg(test)]
mod tests {
    use crate::Codebase;

    fn cb(defs: &str) -> Codebase {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
        c
    }

    /// How many groups the store holds: a check never adds one.
    fn groups(c: &Codebase) -> i64 {
        c.conn
            .query_row("SELECT count(*) FROM groups", [], |r| r.get(0))
            .unwrap()
    }

    /// Same type: a new member, never stored; the name still names the old one (A15).
    #[test]
    fn a_same_typed_redefinition_is_checked_but_not_stored() {
        let c = cb("(def g (fn (n) (* n 2)))");
        let cx = c.eval_context().unwrap();
        let old = cx.resolver().term("g").unwrap();
        let before = groups(&c);
        let r = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) (* n 3)))")
            .unwrap();
        assert_eq!(r.name, "g");
        assert_eq!(r.old, old);
        assert_ne!(r.new, old);
        assert_eq!(r.new.1, 0);
        assert_eq!(r.group.len(), 1);
        assert_eq!(r.names, vec!["g".to_string()]);
        assert_eq!(r.type_text, "(-> Int Int)");
        assert_eq!(r.source, "(def g (fn (n) (* n 3)))");
        assert!(!r.same_as_stored);
        assert_eq!(r.map.name(), "g");
        assert!(!r.map.nodes_at("g/body/fn-body").is_empty());
        // Nothing stored: the name and the term group are as before.
        assert_eq!(c.eval_context().unwrap().resolver().term("g").unwrap(), old);
        assert!(c.term_group(&r.new.0).is_err());
        assert_eq!(groups(&c), before);
        assert!(c.conn.is_autocommit());
    }

    /// A different type is refused naming both (A15), and nothing is stored either way.
    #[test]
    fn a_different_type_is_refused_naming_both() {
        let c = cb("(def g (fn (n) (* n 2)))");
        let cx = c.eval_context().unwrap();
        let before = groups(&c);
        let e = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) \"a\"))")
            .unwrap_err();
        assert_eq!(e[0].code, "debug.redefine_type");
        assert!(
            e[0].message.contains("(-> Int Int)") && e[0].message.contains("String"),
            "{}",
            e[0].message
        );
        assert!(e[0].hint.as_deref().unwrap_or("").contains("update"));
        assert_eq!(groups(&c), before);
        assert!(c.conn.is_autocommit());
    }

    /// A body that types at no type gives its own errors, not a type refusal.
    #[test]
    fn an_ill_typed_body_gives_its_own_errors() {
        let c = cb("(def g (fn (n) (* n 2)))");
        let cx = c.eval_context().unwrap();
        let e = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) (* n \"a\")))")
            .unwrap_err();
        assert!(e.iter().all(|d| d.code != "debug.redefine_type"), "{e:#?}");
        assert!(e[0].code.starts_with("type."), "{e:#?}");
    }

    /// Checked at the old type: a hole, and a more general body, are accepted (B1, B16 c).
    #[test]
    fn holes_and_more_general_bodies_check_at_the_old_type() {
        let c = cb("(def g (fn (n) (* n 2)))");
        let cx = c.eval_context().unwrap();
        let holed = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) ?))")
            .unwrap();
        assert_eq!(holed.type_text, "(-> Int Int)");
        let general = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) n))")
            .unwrap();
        assert_eq!(general.type_text, "(-> Int Int)");
        // The same annotation, written, is accepted; another is refused.
        assert!(
            c.debug_redefinition(&cx, "g", "(def g : (-> Int Int) (fn (n) (+ n 1)))")
                .is_ok()
        );
        let e = c
            .debug_redefinition(&cx, "g", "(def g : (-> Bool Bool) (fn (n) n))")
            .unwrap_err();
        assert_eq!(e[0].code, "debug.redefine_type");
        assert!(e[0].message.contains("(-> Bool Bool)"), "{}", e[0].message);
    }

    /// The stored code again is recognised, for a recursive group's member too (B1, B5).
    #[test]
    fn the_stored_code_again_is_same_as_stored() {
        let c = cb("(def g (fn (n) (* n 2)))\n\
                    (def ev (fn (n) (if (eq n 0) true (od (- n 1)))))\n\
                    (def od (fn (n) (if (eq n 0) false (ev (- n 1)))))");
        let cx = c.eval_context().unwrap();
        let g = c
            .debug_redefinition(&cx, "g", "(def g (fn (n) (* n 2)))")
            .unwrap();
        assert!(g.same_as_stored);
        assert_eq!(g.new, g.old);
        let ev = "(def ev (fn (n) (if (eq n 0) true (od (- n 1)))))";
        let r = c.debug_redefinition(&cx, "ev", ev).unwrap();
        assert!(r.same_as_stored);
        // Checked alone, the sibling is referenced by its stored hash: a group of one.
        assert_eq!(r.group.len(), 1);
        assert_ne!(r.new.0, r.old.0);
        // Self-recursive, polymorphic and annotated definitions too.
        let c2 = cb("(def down (fn (n) (if (eq n 0) 0 (down (- n 1)))))\n\
                     (def id (fn (x) x))\n\
                     (def inc : (-> Int Int) (fn (n) (+ n 1)))");
        let cx2 = c2.eval_context().unwrap();
        for (name, src) in [
            ("down", "(def down (fn (n) (if (eq n 0) 0 (down (- n 1)))))"),
            ("id", "(def id (fn (x) x))"),
            ("inc", "(def inc : (-> Int Int) (fn (n) (+ n 1)))"),
        ] {
            let r = c2.debug_redefinition(&cx2, name, src).unwrap();
            assert!(r.same_as_stored, "{name}");
        }
        let changed = "(def ev (fn (n) (if (eq n 1) true (od (- n 1)))))";
        assert!(
            !c.debug_redefinition(&cx, "ev", changed)
                .unwrap()
                .same_as_stored
        );
        assert!(c.conn.is_autocommit());
    }

    /// Only terms; unknown names and other definitions' sources as `update` says (B1, B16 d).
    #[test]
    fn only_terms_can_be_redefined() {
        let c = cb("(data Color (Red) (Blue))\n(def g (fn (n) n))");
        let cx = c.eval_context().unwrap();
        let kind = c
            .debug_redefinition(&cx, "Color", "(data Color (Red))")
            .unwrap_err();
        assert_eq!(kind[0].code, "debug.redefine_kind");
        assert!(kind[0].message.contains("data type"), "{}", kind[0].message);
        assert_eq!(
            c.debug_redefinition(&cx, "nope", "(def nope 1)")
                .unwrap_err()[0]
                .code,
            "store.not_found"
        );
        assert_eq!(
            c.debug_redefinition(&cx, "g", "(def h (fn (n) n))")
                .unwrap_err()[0]
                .code,
            "store.update_mismatch"
        );
        let law = c
            .debug_redefinition(&cx, "g", "(law g (fn (x) (eq x x)))")
            .unwrap_err();
        assert_eq!(law[0].code, "debug.redefine_kind", "{law:#?}");
    }

    /// Aliases with one body share a hash: all are listed (A16).
    #[test]
    fn every_name_sharing_the_hash_is_listed() {
        let c = cb("(def a (fn (n) (* n 2)))\n(def b (fn (m) (* m 2)))");
        let cx = c.eval_context().unwrap();
        let r = c
            .debug_redefinition(&cx, "a", "(def a (fn (n) (* n 5)))")
            .unwrap();
        assert_eq!(r.names, vec!["a".to_string(), "b".to_string()]);
    }

    /// A namespaced target takes its full name, and a source naming it in full or relative to
    /// its namespace (as `update` does).
    #[test]
    fn a_namespaced_target_resolves_as_update_does() {
        let c = cb("(namespace geo)\n(def area (fn (r) (* r r)))");
        let cx = c.eval_context().unwrap();
        let r = c
            .debug_redefinition(&cx, "geo.area", "(def area (fn (r) (* r 3)))")
            .unwrap();
        assert_eq!(r.name, "geo.area");
        assert_eq!(r.names, vec!["geo.area".to_string()]);
        assert_eq!(r.map.name(), "geo.area");
        assert!(!r.map.nodes_at("geo.area/body/fn-body").is_empty());
        let full = c
            .debug_redefinition(&cx, "geo.area", "(def geo.area (fn (r) (* r 3)))")
            .unwrap();
        assert_eq!(full.new, r.new);
        // The source is canonical, as a stored member's: full names.
        assert!(r.source.contains("geo.area"), "{}", r.source);
    }

    /// The exact type, rows included: an annotation that differs only in a row (closed where
    /// the stored one is open) is refused, though both display alike, and the message then
    /// shows the exact forms.
    #[test]
    fn a_row_difference_is_a_different_type() {
        let c = cb("(def h : (-> Int Int) (fn (n) n))");
        let cx = c.eval_context().unwrap();
        let e = c
            .debug_redefinition(&cx, "h", "(def h : (-> Int (! [] Int)) (fn (n) n))")
            .unwrap_err();
        assert_eq!(e[0].code, "debug.redefine_type", "{e:#?}");
        assert!(e[0].message.contains('!'), "{}", e[0].message);
        assert_eq!(e[0].path.as_deref(), Some("h/type"), "{e:#?}");
    }

    /// Quantifiers in another order are the same type.
    #[test]
    fn quantifier_order_does_not_matter() {
        let c = cb("(def k : (forall (a b) (-> a b a)) (fn (x y) x))");
        let cx = c.eval_context().unwrap();
        let r = c.debug_redefinition(&cx, "k", "(def k : (forall (b a) (-> a b a)) (fn (x y) x))");
        assert!(r.is_ok(), "{:#?}", r.err());
    }

    /// Checked inside an outer transaction (`scratch`, `atomically`), a redefinition rolls back
    /// only its own work: the outer write survives and the outer transaction stays open.
    #[test]
    fn a_check_nests_in_an_outer_transaction() {
        let mut c = cb("(def g (fn (n) (* n 2)))");
        c.atomically(|c| {
            c.define("(def w 1)")?;
            let cx = c.eval_context().unwrap();
            c.debug_redefinition(&cx, "g", "(def g (fn (n) (* n 3)))")
                .unwrap();
            assert!(
                c.debug_redefinition(&cx, "g", "(def g (fn (n) \"a\"))")
                    .is_err()
            );
            assert!(!c.conn.is_autocommit());
            assert!(c.view("w").is_ok());
            Ok(())
        })
        .unwrap();
        assert!(c.view("w").is_ok());
        c.scratch(|c| {
            c.define("(def s 1)").unwrap();
            let cx = c.eval_context().unwrap();
            c.debug_redefinition(&cx, "g", "(def g (fn (n) (* n 3)))")
                .unwrap();
            assert!(!c.conn.is_autocommit());
            assert!(c.view("s").is_ok());
        })
        .unwrap();
        assert!(c.conn.is_autocommit());
    }

    /// `same_as_stored` follows the group hash, which does not keep a written annotation: the
    /// stored code with its own type written on it is the stored code again, for a singleton
    /// and for a recursive group's member. A written annotation of another type is refused.
    #[test]
    fn a_written_annotation_of_the_stored_type_is_the_stored_code() {
        let c = cb("(def g (fn (n) (* n 2)))\n\
                    (def ev (fn (n) (if (eq n 0) true (od (- n 1)))))\n\
                    (def od (fn (n) (if (eq n 0) false (ev (- n 1)))))");
        let cx = c.eval_context().unwrap();
        let ev = "(def ev : (-> Int Bool) (fn (n) (if (eq n 0) true (od (- n 1)))))";
        assert!(c.debug_redefinition(&cx, "ev", ev).unwrap().same_as_stored);
        let g = "(def g : (-> Int Int) (fn (n) (* n 2)))";
        assert!(c.debug_redefinition(&cx, "g", g).unwrap().same_as_stored);
    }
}
