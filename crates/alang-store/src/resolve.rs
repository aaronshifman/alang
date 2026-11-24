//! Name resolution (namespaces spec §4): rewriting the names a batch mentions to full names, and
//! back again, printing a full name as the shortest suffix that resolves to it.

use std::collections::BTreeSet;

use alang_syntax::{
    AstPath, CtorDecl, Diagnostic, Directives, Expr, Form, TopLevel, last_segment, namespace_of,
    qualify, segments,
};
use alang_types::Env;

use crate::walk::{Site, map_expr, map_form};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NameKind {
    Term,
    Type,
    Ctor,
}

impl NameKind {
    fn as_str(self) -> &'static str {
        match self {
            NameKind::Term => "definition",
            NameKind::Type => "type",
            NameKind::Ctor => "constructor",
        }
    }
}

/// The names a batch can see: current names (and the batch's own), plus the builtins, built-in
/// types and prelude types and constructors, which are always visible by their exact name.
#[derive(Debug, Clone, Default)]
pub(crate) struct Scope {
    terms: BTreeSet<String>,
    types: BTreeSet<String>,
    ctors: BTreeSet<String>,
    fixed_terms: BTreeSet<String>,
    fixed_types: BTreeSet<String>,
    fixed_ctors: BTreeSet<String>,
}

fn current(n: &&String) -> bool {
    !n.contains('#')
}

impl Scope {
    /// The current names in `env`, an environment the store's view built, without the
    /// `Name#hash` names of old versions.
    pub fn from_env(env: &Env) -> Scope {
        let base = Env::new();
        let fixed_types: BTreeSet<String> = base.types.keys().cloned().collect();
        let fixed_ctors: BTreeSet<String> = base.ctors.keys().cloned().collect();
        let terms = env.globals.keys().filter(current).cloned().collect();
        let types = env
            .types
            .keys()
            .filter(current)
            .filter(|n| !fixed_types.contains(*n))
            .cloned()
            .collect();
        let ctors = env
            .ctors
            .keys()
            .filter(current)
            .filter(|n| !fixed_ctors.contains(*n))
            .cloned()
            .collect();
        Scope {
            terms,
            types,
            ctors,
            fixed_terms: base.builtins.keys().cloned().collect(),
            fixed_types,
            fixed_ctors,
        }
    }

    pub fn add(&mut self, kind: NameKind, name: String) {
        match kind {
            NameKind::Term => &mut self.terms,
            NameKind::Type => &mut self.types,
            NameKind::Ctor => &mut self.ctors,
        }
        .insert(name);
    }

    fn names(&self, kind: NameKind) -> &BTreeSet<String> {
        match kind {
            NameKind::Term => &self.terms,
            NameKind::Type => &self.types,
            NameKind::Ctor => &self.ctors,
        }
    }

    fn fixed(&self, kind: NameKind) -> &BTreeSet<String> {
        match kind {
            NameKind::Term => &self.fixed_terms,
            NameKind::Type => &self.fixed_types,
            NameKind::Ctor => &self.fixed_ctors,
        }
    }

    /// Every namespace some name is in, at any depth.
    fn namespaces(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for n in self.terms.iter().chain(&self.types).chain(&self.ctors) {
            let segs = segments(n);
            for i in 1..segs.len() {
                out.insert(segs[..i].join("."));
            }
        }
        out
    }
}

/// A name under a library's own dependencies (`lib.a.lib.…`), which suffix search skips.
fn transitive(name: &str) -> bool {
    let s = segments(name);
    s.len() >= 4 && s[0] == "lib" && s[2] == "lib"
}

/// The namespace that owns an `internal` name: everything before its first `internal` segment.
fn owner(name: &str) -> Option<String> {
    let s = segments(name);
    let i = s.iter().position(|x| *x == "internal")?;
    Some(s[..i].join("."))
}

/// Whether code in namespace `ns` may use `name`.
fn visible(name: &str, ns: &str) -> bool {
    match owner(name) {
        None => true,
        Some(o) => o.is_empty() || ns == o || ns.starts_with(&format!("{o}.")),
    }
}

/// `resolve.bad_segment` when a segment of the namespaced name `name` starts with a digit.
fn bad_segment(name: &str, what: &str) -> Option<Diagnostic> {
    let segs = segments(name);
    if segs.len() == 1 {
        return None;
    }
    segs.iter()
        .find(|s| s.starts_with(|c: char| c.is_ascii_digit()))
        .map(|s| {
            Diagnostic::new(
                "resolve.bad_segment",
                format!("`{name}` is not a valid {what}: its segment `{s}` starts with a digit"),
            )
            .hint("each `.`-separated part of a name must be a name on its own")
        })
}

fn checked(name: &str, what: &str) -> Result<(), Diagnostic> {
    match bad_segment(name, what) {
        Some(d) => Err(d),
        None => Ok(()),
    }
}

fn ambiguous(what: &str, x: &str, hits: &[String]) -> Diagnostic {
    let list: Vec<String> = hits.iter().map(|h| format!("`{h}`")).collect();
    Diagnostic::new(
        "resolve.ambiguous",
        format!("the {what} `{x}` could be any of {}", list.join(", ")),
    )
    .hint("write more of the name, or add `(use NAMESPACE)` for the one you mean")
}

fn at_form(d: Diagnostic, root: &str) -> Diagnostic {
    if d.path.is_some() {
        d
    } else {
        d.at_path(&AstPath::root(root))
    }
}

fn ctor_name(c: &CtorDecl) -> &str {
    match c {
        CtorDecl::Plain { name, .. } | CtorDecl::Gadt { name, .. } => name,
    }
}

/// A constructor binder in the data type `data` (a full name): a plain name goes into the
/// type's namespace; a namespaced one must already be in it.
fn ctor_binder(data: &str, n: &str) -> Result<String, Diagnostic> {
    let ns = namespace_of(data);
    if segments(n).len() == 1 {
        return Ok(qualify(ns, n));
    }
    if namespace_of(n) == ns {
        return Ok(n.to_string());
    }
    Err(Diagnostic::new(
        "resolve.ctor_namespace",
        format!("the constructor `{n}` must be in the namespace of its type `{data}`"),
    )
    .hint(format!("write it as `{}`", last_segment(n))))
}

/// `forms` with their binders put in the namespace `ns`: `(def map …)` in `std.list` defines
/// `std.list.map`. Constructors go into their type's namespace, and a spec's target or a law's
/// name into `ns` like a definition's.
pub(crate) fn qualify_binders(ns: &str, forms: Vec<Form>) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for f in forms {
        let root = f.name().to_string();
        let r = map_form(&f, &mut |site, n, _| match site {
            Site::DefBinder => checked(n, "definition name").map(|()| qualify(ns, n)),
            Site::DataBinder => checked(n, "type name").map(|()| qualify(ns, n)),
            Site::CtorBinder(data) => ctor_binder(&qualify(ns, data), n),
            _ => Ok(n.to_string()),
        });
        match r {
            Ok(f) => out.push(f),
            Err(ds) => errs.extend(ds.into_iter().map(|d| at_form(d, &root))),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// The names `forms` (already qualified) define. Specs and laws define nothing code can
/// refer to.
pub(crate) fn binder_names(forms: &[Form]) -> Vec<(NameKind, String)> {
    let mut out = Vec::new();
    for f in forms {
        match f {
            Form::Top(TopLevel::Def(d)) => out.push((NameKind::Term, d.name.clone())),
            Form::Top(TopLevel::Data(d)) => {
                out.push((NameKind::Type, d.name.clone()));
                for c in &d.ctors {
                    out.push((NameKind::Ctor, ctor_name(c).to_string()));
                }
            }
            Form::Spec(_) | Form::Law(_) => {}
        }
    }
    out
}

/// The full namespace a `use` path names: itself, or the one namespace ending in it.
fn resolve_namespace(scope: &Scope, p: &str) -> Result<String, Diagnostic> {
    let all = scope.namespaces();
    if all.contains(p) {
        return Ok(p.to_string());
    }
    let suffix = format!(".{p}");
    let hits: Vec<String> = all
        .into_iter()
        .filter(|n| n.ends_with(&suffix) && !transitive(n))
        .collect();
    match hits.as_slice() {
        [one] => Ok(one.clone()),
        [] => Err(Diagnostic::new(
            "resolve.unknown_namespace",
            format!("there is no namespace `{p}`"),
        )
        .hint("a namespace exists once something is defined in it; see `ls`")),
        _ => Err(ambiguous("namespace", p, &hits)),
    }
}

/// Resolves names for one batch: its scope and directives.
pub(crate) struct Resolver<'a> {
    scope: &'a Scope,
    /// The batch's namespace (`""` for the root).
    ns: String,
    /// The batch's `use`s, as full namespaces.
    uses: Vec<String>,
}

impl<'a> Resolver<'a> {
    pub fn new(scope: &'a Scope, d: &Directives) -> Result<Resolver<'a>, Vec<Diagnostic>> {
        let ns = d.namespace.clone().unwrap_or_default();
        let mut errs: Vec<Diagnostic> = bad_segment(&ns, "namespace").into_iter().collect();
        let mut uses = Vec::new();
        for u in &d.uses {
            match resolve_namespace(scope, u) {
                Ok(full) => uses.push(full),
                Err(e) => errs.push(e),
            }
        }
        if errs.is_empty() {
            Ok(Resolver { scope, ns, uses })
        } else {
            Err(errs)
        }
    }

    /// The full name the reference `x` of `kind` stands for (spec §4; local binders are the
    /// walker's job). A name nothing matches comes back unchanged, for the checker to report.
    pub fn resolve(&self, kind: NameKind, x: &str) -> Result<String, Diagnostic> {
        let names = self.scope.names(kind);
        let mut private: Option<String> = None;
        let mut usable = |n: &str| -> bool {
            if !names.contains(n) {
                return false;
            }
            if visible(n, &self.ns) {
                return true;
            }
            private.get_or_insert_with(|| n.to_string());
            false
        };
        // 3. The batch's namespace, then its `use`s.
        if !self.ns.is_empty() {
            let c = qualify(&self.ns, x);
            if usable(&c) {
                return Ok(c);
            }
        }
        let hits: Vec<String> = self
            .uses
            .iter()
            .map(|u| qualify(u, x))
            .filter(|c| usable(c))
            .collect();
        match hits.as_slice() {
            [one] => return Ok(one.clone()),
            [] => {}
            _ => return Err(ambiguous(kind.as_str(), x, &hits)),
        }
        // 4. The exact name. 5. A builtin or prelude name.
        if usable(x) || self.scope.fixed(kind).contains(x) {
            return Ok(x.to_string());
        }
        // 6. The one name ending in `.x`, skipping libraries' own dependencies.
        let suffix = format!(".{x}");
        let hits: Vec<String> = names
            .iter()
            .filter(|n| n.ends_with(&suffix) && !transitive(n))
            .filter(|n| usable(n))
            .cloned()
            .collect();
        match hits.as_slice() {
            [one] => return Ok(one.clone()),
            [] => {}
            _ => return Err(ambiguous(kind.as_str(), x, &hits)),
        }
        // 7.
        match private {
            Some(n) => Err(Diagnostic::new(
                "resolve.private",
                format!("`{n}` is internal to `{}`", owner(&n).unwrap_or_default()),
            )
            .hint("only code in that namespace can use it")),
            None => Ok(x.to_string()),
        }
    }

    fn site(&self, site: Site<'_>, n: &str) -> Result<String, Diagnostic> {
        match site {
            Site::Term => self.resolve(NameKind::Term, n),
            Site::Type => self.resolve(NameKind::Type, n),
            Site::Ctor => self.resolve(NameKind::Ctor, n),
            Site::Local if segments(n).len() > 1 => Err(Diagnostic::new(
                "resolve.bad_segment",
                format!("the local name `{n}` contains `.`"),
            )
            .hint("`.` separates namespaces; local names can't contain it")),
            _ => Ok(n.to_string()),
        }
    }

    /// `forms` (binders already qualified) with every name they mention resolved.
    pub fn resolve_refs(&self, forms: Vec<Form>) -> Result<Vec<Form>, Vec<Diagnostic>> {
        let mut out = Vec::new();
        let mut errs = Vec::new();
        for f in forms {
            let root = f.name().to_string();
            match map_form(&f, &mut |s, n, _| self.site(s, n)) {
                Ok(f) => out.push(f),
                Err(ds) => errs.extend(ds.into_iter().map(|d| at_form(d, &root))),
            }
        }
        if errs.is_empty() { Ok(out) } else { Err(errs) }
    }

    pub fn resolve_expr(&self, e: &Expr) -> Result<Expr, Vec<Diagnostic>> {
        map_expr(e, &mut |s, n, _| self.site(s, n))
    }

    /// The shortest suffix of `full` that resolves back to it here with `locals` in scope, or
    /// `full` itself.
    fn shortest(&self, kind: NameKind, full: &str, locals: &[String]) -> String {
        let segs = segments(full);
        for i in (0..segs.len()).rev() {
            let cand = segs[i..].join(".");
            if kind == NameKind::Term && locals.contains(&cand) {
                continue;
            }
            if self.resolve(kind, &cand).ok().as_deref() == Some(full) {
                return cand;
            }
        }
        full.to_string()
    }

    /// `form` (full names) as written in this resolver's namespace, with short names.
    fn shorten_form(&self, form: &Form) -> Form {
        let relative = |n: &str| -> String {
            if self.ns.is_empty() {
                return n.to_string();
            }
            match n
                .strip_prefix(self.ns.as_str())
                .and_then(|r| r.strip_prefix('.'))
            {
                Some(r) => r.to_string(),
                None => n.to_string(),
            }
        };
        map_form(form, &mut |site, n, locals| {
            Ok(match site {
                Site::Term => self.shortest(NameKind::Term, n, locals),
                Site::Type => self.shortest(NameKind::Type, n, locals),
                Site::Ctor => self.shortest(NameKind::Ctor, n, locals),
                Site::DefBinder | Site::DataBinder => relative(n),
                Site::CtorBinder(data) if namespace_of(n) == namespace_of(data) => {
                    last_segment(n).to_string()
                }
                Site::CtorBinder(_) | Site::Local => n.to_string(),
            })
        })
        .expect("shortening never fails")
    }
}

/// How `view` and export show the stored `form` bound to `name`: with a `(namespace …)` header
/// for a namespaced name, and every reference as the shortest suffix that resolves back to it.
/// For a spec, `name` is its target.
pub(crate) fn display_source(scope: &Scope, name: &str, form: &Form) -> String {
    let ns = namespace_of(name);
    let d = Directives {
        namespace: (!ns.is_empty()).then(|| ns.to_string()),
        uses: Vec::new(),
    };
    let Ok(r) = Resolver::new(scope, &d) else {
        return form.to_sexpr().to_string();
    };
    let text = r.shorten_form(form).to_sexpr().to_string();
    match &d.namespace {
        Some(ns) => format!("(namespace {ns})\n{text}"),
        None => text,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::{parse_batch, parse_forms};

    fn scope(terms: &[&str], types: &[&str], ctors: &[&str]) -> Scope {
        let mut s = Scope::from_env(&Env::new());
        for t in terms {
            s.add(NameKind::Term, t.to_string());
        }
        for t in types {
            s.add(NameKind::Type, t.to_string());
        }
        for c in ctors {
            s.add(NameKind::Ctor, c.to_string());
        }
        s
    }

    fn dirs(ns: Option<&str>, uses: &[&str]) -> Directives {
        Directives {
            namespace: ns.map(str::to_string),
            uses: uses.iter().map(|u| u.to_string()).collect(),
        }
    }

    fn res(s: &Scope, d: &Directives, x: &str) -> Result<String, String> {
        Resolver::new(s, d)
            .map_err(|ds| ds[0].code.clone())?
            .resolve(NameKind::Term, x)
            .map_err(|d| d.code)
    }

    #[test]
    fn resolution_follows_the_rules_in_order() {
        let s = scope(
            &[
                "map",
                "std.list.map",
                "std.array.map",
                "app.map",
                "app.util.go",
                "lib.a.lib.b.deep",
                "lib.a.top",
            ],
            &[],
            &[],
        );
        let root = dirs(None, &[]);
        // 3: the batch's namespace first, then its `use`s; two `use`s that match are ambiguous.
        assert_eq!(
            res(&s, &dirs(Some("app"), &[]), "map"),
            Ok("app.map".into())
        );
        assert_eq!(
            res(&s, &dirs(None, &["std.list"]), "map"),
            Ok("std.list.map".into())
        );
        assert_eq!(
            res(&s, &dirs(None, &["std.list", "std.array"]), "map"),
            Err("resolve.ambiguous".into())
        );
        // A `use` path resolves by suffix too.
        assert_eq!(
            res(&s, &dirs(None, &["list"]), "map"),
            Ok("std.list.map".into())
        );
        // 4: an exact name.
        assert_eq!(res(&s, &root, "map"), Ok("map".into()));
        assert_eq!(res(&s, &root, "std.array.map"), Ok("std.array.map".into()));
        // 5: builtins.
        assert_eq!(res(&s, &dirs(Some("app"), &[]), "+"), Ok("+".into()));
        // 6: a unique suffix.
        assert_eq!(res(&s, &root, "util.go"), Ok("app.util.go".into()));
        assert_eq!(res(&s, &root, "go"), Ok("app.util.go".into()));
        assert_eq!(
            res(&s, &dirs(Some("other"), &[]), "array.map"),
            Ok("std.array.map".into())
        );
        // 6 skips a library's own dependencies; a full name still reaches them.
        assert_eq!(res(&s, &root, "deep"), Ok("deep".into()));
        assert_eq!(
            res(&s, &root, "lib.a.lib.b.deep"),
            Ok("lib.a.lib.b.deep".into())
        );
        assert_eq!(res(&s, &root, "top"), Ok("lib.a.top".into()));
        // 7: nothing matches, so the name is left for the checker to report.
        assert_eq!(res(&s, &root, "nope"), Ok("nope".into()));
        assert_eq!(
            res(&s, &dirs(None, &["nowhere"]), "map"),
            Err("resolve.unknown_namespace".into())
        );
    }

    #[test]
    fn several_suffix_matches_are_ambiguous() {
        let s = scope(&["std.list.map", "std.array.map"], &[], &[]);
        let d = Resolver::new(&s, &dirs(None, &[]))
            .unwrap()
            .resolve(NameKind::Term, "map")
            .unwrap_err();
        assert_eq!(d.code, "resolve.ambiguous");
        assert!(
            d.message.contains("`std.array.map`") && d.message.contains("`std.list.map`"),
            "{}",
            d.message
        );
    }

    #[test]
    fn internal_names_are_private_to_their_owner() {
        let s = scope(&["m.internal.h", "m.sub.internal.k"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(Some("m"), &[]), "internal.h"),
            Ok("m.internal.h".into())
        );
        assert_eq!(
            res(&s, &dirs(Some("m.deeper"), &[]), "m.internal.h"),
            Ok("m.internal.h".into())
        );
        assert_eq!(
            res(&s, &dirs(None, &[]), "m.internal.h"),
            Err("resolve.private".into())
        );
        assert_eq!(
            res(&s, &dirs(None, &[]), "h"),
            Err("resolve.private".into())
        );
        assert_eq!(
            res(&s, &dirs(Some("m"), &[]), "k"),
            Err("resolve.private".into())
        );
    }

    #[test]
    fn kinds_are_resolved_separately() {
        let s = scope(&["geo.area"], &["geo.Shape"], &["geo.Circle"]);
        let r = Resolver::new(&s, &dirs(None, &[])).unwrap();
        assert_eq!(r.resolve(NameKind::Type, "Shape").unwrap(), "geo.Shape");
        assert_eq!(r.resolve(NameKind::Ctor, "Circle").unwrap(), "geo.Circle");
        assert_eq!(r.resolve(NameKind::Term, "Circle").unwrap(), "Circle");
        assert_eq!(r.resolve(NameKind::Ctor, "Some").unwrap(), "Some");
        assert_eq!(r.resolve(NameKind::Type, "Int").unwrap(), "Int");
    }

    #[test]
    fn a_batch_is_qualified_then_resolved() {
        let b = parse_batch(
            "(namespace geo)\n(data Shape (Circle Float))\n\
             (def area (fn (s) (match s ((Circle r) (*. r r)))))\n(def unit-circle (Circle 1.0))",
        )
        .unwrap();
        let forms = qualify_binders("geo", b.forms).unwrap();
        let mut s = scope(&[], &[], &[]);
        for (k, n) in binder_names(&forms) {
            s.add(k, n);
        }
        let forms = Resolver::new(&s, &b.directives)
            .unwrap()
            .resolve_refs(forms)
            .unwrap();
        let text: Vec<String> = forms.iter().map(|f| f.to_sexpr().to_string()).collect();
        assert_eq!(
            text,
            vec![
                "(data geo.Shape (geo.Circle Float))",
                "(def geo.area (fn (s) (match s ((geo.Circle r) (*. r r)))))",
                "(def geo.unit-circle (geo.Circle 1.0))",
            ]
        );
    }

    #[test]
    fn constructors_live_in_their_types_namespace() {
        let forms = parse_batch("(data geo.Shape (geo.Circle Float) (Square Float))")
            .unwrap()
            .forms;
        assert_eq!(
            qualify_binders("", forms).unwrap()[0]
                .to_sexpr()
                .to_string(),
            "(data geo.Shape (geo.Circle Float) (geo.Square Float))"
        );
        let forms = parse_batch("(data geo.Shape (other.Circle Float))")
            .unwrap()
            .forms;
        assert_eq!(
            qualify_binders("", forms).unwrap_err()[0].code,
            "resolve.ctor_namespace"
        );
        let forms = parse_batch("(def a.1b 1)").unwrap().forms;
        assert_eq!(
            qualify_binders("", forms).unwrap_err()[0].code,
            "resolve.bad_segment"
        );
        let s = scope(&[], &[], &[]);
        let e = parse_forms("(def f (fn (a.b) 1))").unwrap();
        let r = Resolver::new(&s, &dirs(None, &[])).unwrap();
        assert_eq!(
            r.resolve_refs(e).unwrap_err()[0].code,
            "resolve.bad_segment"
        );
    }

    #[test]
    fn printing_uses_the_shortest_suffix_that_resolves_back() {
        let s = scope(
            &["geo.area", "text.area", "geo.scale", "inc"],
            &["geo.Shape"],
            &["geo.Circle"],
        );
        let form = parse_forms(
            "(def geo.big (fn (s) (geo.scale (geo.area s) (text.area \"x\") (inc 1) (geo.Circle 2.0))))",
        )
        .unwrap()
        .remove(0);
        let text = display_source(&s, "geo.big", &form);
        assert_eq!(
            text,
            "(namespace geo)\n(def big (fn (s) (scale (area s) (text.area \"x\") (inc 1) (Circle 2.0))))"
        );
        // Reading it back gives the same form.
        let b = parse_batch(&text).unwrap();
        let back = qualify_binders("geo", b.forms).unwrap();
        let back = Resolver::new(&s, &b.directives)
            .unwrap()
            .resolve_refs(back)
            .unwrap();
        assert_eq!(back[0], form);
        // A local named `scale` captures the short name, so more of it is printed.
        let root = parse_forms("(def main (fn (scale) (geo.scale scale)))")
            .unwrap()
            .remove(0);
        assert_eq!(
            display_source(&s, "main", &root),
            "(def main (fn (scale) (geo.scale scale)))"
        );
    }

    #[test]
    fn a_spec_in_a_namespace_targets_a_namespaced_definition() {
        let b = parse_batch(
            "(namespace geo)\n(def double (fn (x) (* 2 x)))\n\
             (spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))",
        )
        .unwrap();
        let forms = qualify_binders("geo", b.forms).unwrap();
        let mut s = scope(&[], &[], &[]);
        for (k, n) in binder_names(&forms) {
            s.add(k, n);
        }
        assert_eq!(
            binder_names(&forms).len(),
            1,
            "a spec defines no name code can use"
        );
        let forms = Resolver::new(&s, &b.directives)
            .unwrap()
            .resolve_refs(forms)
            .unwrap();
        assert_eq!(forms[1].name(), "geo.double");
        assert_eq!(
            forms[1].to_sexpr().to_string(),
            "(spec geo.double : (-> Int Int) (prop even (fn (n) (eq (% (geo.double n) 2) 0))))"
        );
        assert_eq!(
            display_source(&s, "geo.double", &forms[1]),
            "(namespace geo)\n(spec double : (-> Int Int) (prop even (fn (n) (eq (% (double n) 2) 0))))"
        );
    }
}
