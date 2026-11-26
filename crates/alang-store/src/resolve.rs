//! Name resolution (namespaces spec §4): rewriting the names a batch mentions to full names, and
//! back again, printing a full name as the shortest suffix that resolves to it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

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

/// The names of one kind, with an index from each name's tail (the text after its last `.`) to
/// the names with that tail. A name ends in `.x` only if its tail is `x`'s tail, so suffix
/// search only looks at those. The tail is taken on the raw text, not on `segments`, so atomic
/// names such as `geo.+.` are found exactly as a scan would find them.
#[derive(Debug, Clone, Default)]
struct Names {
    all: BTreeSet<String>,
    by_tail: BTreeMap<String, BTreeSet<String>>,
}

fn tail(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

impl Names {
    fn insert(&mut self, name: String) {
        self.by_tail
            .entry(tail(&name).to_string())
            .or_default()
            .insert(name.clone());
        self.all.insert(name);
    }

    fn contains(&self, name: &str) -> bool {
        self.all.contains(name)
    }

    /// The names ending in `.x`, in order.
    fn ending_in<'s>(&'s self, x: &str) -> impl Iterator<Item = &'s String> {
        let suffix = format!(".{x}");
        self.by_tail
            .get(tail(x))
            .into_iter()
            .flatten()
            .filter(move |n| n.ends_with(&suffix))
    }
}

impl FromIterator<String> for Names {
    fn from_iter<I: IntoIterator<Item = String>>(iter: I) -> Self {
        let mut out = Names::default();
        for n in iter {
            out.insert(n);
        }
        out
    }
}

/// The names a batch can see: current names (and the batch's own), plus the builtins, built-in
/// types and prelude types and constructors, which are always visible by their exact name.
#[derive(Debug, Clone, Default)]
pub(crate) struct Scope {
    terms: Names,
    types: Names,
    ctors: Names,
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

    fn names(&self, kind: NameKind) -> &Names {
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

    /// The names under `ns.`, with `ns.` stripped (builtins and prelude names kept): what code
    /// in a library rooted at `ns` sees, relative to that root.
    pub fn relative_to(&self, ns: &str) -> Scope {
        let strip = |names: &Names| -> Names {
            names
                .all
                .iter()
                .filter_map(|n| crate::libs::relative(ns, n).map(str::to_string))
                .collect()
        };
        Scope {
            terms: strip(&self.terms),
            types: strip(&self.types),
            ctors: strip(&self.ctors),
            fixed_terms: self.fixed_terms.clone(),
            fixed_types: self.fixed_types.clone(),
            fixed_ctors: self.fixed_ctors.clone(),
        }
    }

    /// Whether `name` is a builtin, built-in type or prelude name of `kind`.
    pub fn is_fixed(&self, kind: NameKind, name: &str) -> bool {
        self.fixed(kind).contains(name)
    }

    /// Whether `name` is one of the scope's own (current or batch) names of `kind`, as opposed
    /// to a builtin or prelude name or nothing at all.
    pub fn is_named(&self, kind: NameKind, name: &str) -> bool {
        self.names(kind).contains(name)
    }

    /// Every namespace some name is in, at any depth.
    fn namespaces(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for n in self
            .terms
            .all
            .iter()
            .chain(&self.types.all)
            .chain(&self.ctors.all)
        {
            let segs = segments(n);
            for i in 1..segs.len() {
                out.insert(segs[..i].join("."));
            }
        }
        out
    }
}

/// A name under a library's own dependencies (`lib.a.lib.…`), which suffix search skips.
pub(crate) fn transitive(name: &str) -> bool {
    let s = segments(name);
    s.len() >= 4 && s[0] == "lib" && s[2] == "lib"
}

/// The namespace that owns an `internal` name: everything before the first `internal` segment
/// of its namespace. A last segment `internal` doesn't count: `m.internal` is a public name.
pub(crate) fn owner(name: &str) -> Option<String> {
    let s = segments(name);
    let i = s[..s.len() - 1].iter().position(|x| *x == "internal")?;
    Some(s[..i].join("."))
}

/// Whether code in namespace `ns` may use `name`.
pub(crate) fn visible(name: &str, ns: &str) -> bool {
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

/// `full`, the binder `n` put in the namespace `ns`, or `resolve.bad_segment` when that made one
/// atomic name (`geo.+.`) instead of a name in `ns`.
fn in_namespace(ns: &str, n: &str, full: String) -> Result<String, Diagnostic> {
    if ns.is_empty() || segments(&full).len() > 1 {
        return Ok(full);
    }
    Err(Diagnostic::new(
        "resolve.bad_segment",
        format!("`{n}` can't be defined in namespace `{ns}`: `{full}` is not a name in `{ns}`"),
    )
    .hint("a name that starts or ends with `.` can only be defined at the root"))
}

/// `resolve.bad_segment` when the namespace `ns` (non-empty) isn't a list of segments, like
/// `a..b` or `a.`.
fn bad_namespace(ns: &str) -> Option<Diagnostic> {
    if ns.is_empty() || !ns.contains('.') || segments(ns).len() > 1 {
        return bad_segment(ns, "namespace");
    }
    Some(
        Diagnostic::new(
            "resolve.bad_segment",
            format!("`{ns}` is not a valid namespace: it has an empty segment"),
        )
        .hint("a namespace is names separated by single `.`s, like `geo.shapes`"),
    )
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

fn private_err(n: &str) -> Diagnostic {
    Diagnostic::new(
        "resolve.private",
        format!("`{n}` is internal to `{}`", owner(n).unwrap_or_default()),
    )
    .hint("only code in that namespace can use it")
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

/// A constructor binder `n` in the data type `data` (both as written in a batch in namespace
/// `ns`): a plain name goes into the type's namespace; a namespaced one is relative to `ns`, like
/// any binder, and must land in the type's namespace.
fn ctor_binder(ns: &str, data: &str, n: &str) -> Result<String, Diagnostic> {
    let data = qualify(ns, data);
    let data_ns = namespace_of(&data);
    if segments(n).len() == 1 {
        return in_namespace(data_ns, n, qualify(data_ns, n));
    }
    let full = qualify(ns, n);
    if namespace_of(&full) == data_ns {
        return Ok(full);
    }
    Err(Diagnostic::new(
        "resolve.ctor_namespace",
        format!("the constructor `{full}` must be in the namespace of its type `{data}`"),
    )
    .hint(format!("write it as `{}`", last_segment(n))))
}

/// The names of the builtins, built-in types and prelude types and constructors.
fn built_in_names() -> &'static BTreeSet<String> {
    static NAMES: OnceLock<BTreeSet<String>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let env = Env::new();
        env.types
            .keys()
            .chain(env.ctors.keys())
            .chain(env.builtins.keys())
            .cloned()
            .collect()
    })
}

/// `resolve.reserved_name` when the namespaced name `full` ends in a built-in name: code in its
/// namespace could no longer reach the built-in. The root has its own checks
/// (`resolve.builtin_name`, `resolve.duplicate_type`, …).
pub(crate) fn reserved(full: &str, what: &str) -> Result<(), Diagnostic> {
    let last = last_segment(full);
    if namespace_of(full).is_empty() || !built_in_names().contains(last) {
        return Ok(());
    }
    Err(Diagnostic::new(
        "resolve.reserved_name",
        format!("the {what} `{full}` ends in `{last}`, a built-in name"),
    )
    .hint(format!(
        "`{last}` would hide the built-in in its namespace; choose another name"
    )))
}

/// `forms` with their binders put in the namespace `ns`: `(def map …)` in `std.list` defines
/// `std.list.map`. Constructors go into their type's namespace, and a spec's target or a law's
/// name into `ns` like a definition's.
pub(crate) fn qualify_binders(ns: &str, forms: Vec<Form>) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for f in forms {
        let root = qualify(ns, f.name());
        // A spec's (or an assumption's) target is an existing name, not a new one.
        let new_name = !matches!(f, Form::Spec(_) | Form::AssumeTotal(_));
        let r = map_form(&f, &mut |site, n, _| {
            let (full, what) = match site {
                Site::DefBinder => {
                    checked(n, "definition name")?;
                    (in_namespace(ns, n, qualify(ns, n))?, "definition")
                }
                Site::DataBinder => {
                    checked(n, "type name")?;
                    (in_namespace(ns, n, qualify(ns, n))?, "type")
                }
                Site::CtorBinder(data) => (ctor_binder(ns, data, n)?, "constructor"),
                _ => return Ok(n.to_string()),
            };
            if new_name {
                reserved(&full, what)?;
            }
            Ok(full)
        });
        match r {
            Ok(f) => out.push(f),
            Err(ds) => errs.extend(ds.into_iter().map(|d| at_form(d, &root))),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// The names `forms` (already qualified) define. Specs, laws and assumptions define nothing code can
/// refer to.
pub(crate) fn binder_names(forms: &[Form]) -> Vec<(NameKind, String)> {
    let mut out = Vec::new();
    for f in forms {
        form_binders(f, &mut out);
    }
    out
}

fn form_binders(f: &Form, out: &mut Vec<(NameKind, String)>) {
    match f {
        Form::Top(TopLevel::Def(d)) => out.push((NameKind::Term, d.name.clone())),
        Form::Top(TopLevel::Data(d)) => {
            out.push((NameKind::Type, d.name.clone()));
            for c in &d.ctors {
                out.push((NameKind::Ctor, ctor_name(c).to_string()));
            }
        }
        Form::Spec(_) | Form::Law(_) | Form::Refines(_) | Form::AssumeTotal(_) => {}
    }
}

/// The full namespace a `use` path names: itself, or the one namespace in `all` ending in it.
fn resolve_namespace(all: &BTreeSet<String>, p: &str) -> Result<String, Diagnostic> {
    if all.contains(p) {
        return Ok(p.to_string());
    }
    let suffix = format!(".{p}");
    let hits: Vec<String> = all
        .iter()
        .filter(|n| n.ends_with(&suffix) && !transitive(n))
        .cloned()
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
        let mut errs: Vec<Diagnostic> = bad_namespace(&ns).into_iter().collect();
        let mut uses = Vec::new();
        let all = if d.uses.is_empty() {
            BTreeSet::new()
        } else {
            scope.namespaces()
        };
        for u in &d.uses {
            match resolve_namespace(&all, u) {
                Ok(full) if uses.contains(&full) => {}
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
        // A private name written in full is private, whatever else ends in it.
        if names.contains(x) {
            return Err(private_err(x));
        }
        // 6. The one name ending in `.x`, skipping libraries' own dependencies.
        let hits: Vec<String> = names
            .ending_in(x)
            .filter(|n| !transitive(n))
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
            Some(n) => Err(private_err(&n)),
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

    /// `e` with every name it mentions resolved.
    pub fn resolve_expr(&self, e: &Expr) -> Result<Expr, Vec<Diagnostic>> {
        map_expr(e, &mut |s, n, _| self.site(s, n))
    }

    /// The shortest suffix of `full` (`full` included) that resolves back to it here with
    /// `locals` in scope, or `None` when none does.
    fn shortest(&self, kind: NameKind, full: &str, locals: &[String]) -> Option<String> {
        let segs = segments(full);
        for i in (0..segs.len()).rev() {
            let cand = segs[i..].join(".");
            if kind == NameKind::Term && locals.contains(&cand) {
                continue;
            }
            if self.resolve(kind, &cand).ok().as_deref() == Some(full) {
                return Some(cand);
            }
        }
        None
    }

    /// `form` (full names) as written in this resolver's namespace, with short names, and
    /// whether every reference could be written so that it resolves back. A reference that
    /// can't is left in full.
    fn shorten_form(&self, form: &Form) -> (Form, bool) {
        let mut ok = true;
        let mut short = |kind: NameKind, n: &str, locals: &[String]| -> String {
            self.shortest(kind, n, locals).unwrap_or_else(|| {
                ok = false;
                n.to_string()
            })
        };
        let relative = |n: &str| -> String {
            if self.ns.is_empty() {
                return n.to_string();
            }
            debug_assert!(
                n.starts_with(&format!("{}.", self.ns)),
                "the binder `{n}` is not under `{}`",
                self.ns
            );
            match n
                .strip_prefix(self.ns.as_str())
                .and_then(|r| r.strip_prefix('.'))
            {
                Some(r) => r.to_string(),
                None => n.to_string(),
            }
        };
        let form = map_form(form, &mut |site, n, locals| {
            Ok(match site {
                Site::Term => short(NameKind::Term, n, locals),
                Site::Type => short(NameKind::Type, n, locals),
                Site::Ctor => short(NameKind::Ctor, n, locals),
                Site::DefBinder | Site::DataBinder => relative(n),
                Site::CtorBinder(data) if namespace_of(n) == namespace_of(data) => {
                    last_segment(n).to_string()
                }
                Site::CtorBinder(_) | Site::Local => n.to_string(),
            })
        })
        .expect("shortening never fails");
        (form, ok)
    }
}

/// `form` (full names) with every name under `ns.` made relative to `ns`, or the names it
/// mentions that are neither under `ns` nor fixed (builtins and prelude names). Local names are
/// left alone.
pub(crate) fn relativize(scope: &Scope, ns: &str, form: &Form) -> Result<Form, Vec<String>> {
    let mut outside: Vec<String> = Vec::new();
    let f = map_form(form, &mut |site, n, _| {
        let kind = match site {
            Site::Local => return Ok(n.to_string()),
            Site::Term => Some(NameKind::Term),
            Site::Type => Some(NameKind::Type),
            Site::Ctor => Some(NameKind::Ctor),
            Site::DefBinder | Site::DataBinder | Site::CtorBinder(_) => None,
        };
        if let Some(r) = crate::libs::relative(ns, n) {
            return Ok(r.to_string());
        }
        if kind.is_some_and(|k| scope.is_fixed(k, n)) {
            return Ok(n.to_string());
        }
        if !outside.iter().any(|o| o == n) {
            outside.push(n.to_string());
        }
        Ok(n.to_string())
    })
    .expect("relativizing never fails");
    if outside.is_empty() {
        Ok(f)
    } else {
        Err(outside)
    }
}

/// `source` read as a batch against `scope`: parsed, its binders put in its namespace and
/// added to the scope, and the names it mentions resolved.
pub(crate) fn read_back(scope: &Scope, source: &str) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let batch = alang_syntax::parse_batch(source)?;
    let ns = batch.directives.namespace.clone().unwrap_or_default();
    let forms = qualify_binders(&ns, batch.forms)?;
    let own = binder_names(&forms);
    let owned;
    let scope = if own.iter().all(|(k, n)| scope.names(*k).contains(n)) {
        scope
    } else {
        let mut s = scope.clone();
        for (k, n) in own {
            s.add(k, n);
        }
        owned = s;
        &owned
    };
    Resolver::new(scope, &batch.directives)?.resolve_refs(forms)
}

/// How `view` and export show the stored `form` bound to `name`: with a `(namespace …)` header
/// for a namespaced name, and every reference as the shortest suffix that resolves back to it.
/// For a spec, `name` is its target. The form's own binders are added to `scope` here.
///
/// When some reference can't be written under the header at all (a root `map` that `app.map`
/// hides, say), the whole form is printed at the root instead: no header, full binders. A form
/// that needs both its namespace's `internal` names and such a hidden root name has no spelling;
/// it is printed at the root, and reading it back fails with `resolve.private`.
pub(crate) fn display_source(scope: &Scope, name: &str, form: &Form) -> String {
    let mut own = Vec::new();
    form_binders(form, &mut own);
    // `view` and export print current names, whose binders are already in `scope`; cloning it
    // for every form would make exporting quadratic, so clone only when a binder is missing.
    let owned;
    let scope = if own.iter().all(|(k, n)| scope.names(*k).contains(n)) {
        scope
    } else {
        let mut s = scope.clone();
        for (k, n) in own {
            s.add(k, n);
        }
        owned = s;
        &owned
    };
    let ns = namespace_of(name);
    if !ns.is_empty() {
        let d = Directives {
            namespace: Some(ns.to_string()),
            uses: Vec::new(),
        };
        if let Ok(r) = Resolver::new(scope, &d) {
            let (short, ok) = r.shorten_form(form);
            if ok {
                return format!("(namespace {ns})\n{}", short.to_sexpr());
            }
        }
    }
    let root = Resolver {
        scope,
        ns: String::new(),
        uses: Vec::new(),
    };
    root.shorten_form(form).0.to_sexpr().to_string()
}

/// Where std is mounted in every image.
const STD: &str = "lib.std.";

/// The kind of name a checker diagnostic says is unknown, if it is one of those.
fn unknown_kind(code: &str) -> Option<NameKind> {
    match code {
        "resolve.unknown_var" => Some(NameKind::Term),
        "resolve.unknown_ctor" => Some(NameKind::Ctor),
        "resolve.unknown_type" => Some(NameKind::Type),
        _ => None,
    }
}

/// The name a `resolve.unknown_*` diagnostic is about. The checker writes these messages as
/// "unknown {what} `{name}`" (alang-types `unknown_name` and `annot`), so it is the first
/// backticked span. This is the one place that format is relied on.
fn unknown_in(d: &Diagnostic) -> Option<&str> {
    let (_, rest) = d.message.split_once('`')?;
    rest.split_once('`').map(|(name, _)| name)
}

/// The name in a checker "did you mean `name`?" hint.
fn suggested(hint: &str) -> Option<&str> {
    hint.strip_prefix("did you mean `")?.strip_suffix("`?")
}

/// Whether `name` is a std name code outside std cannot use: an internal one, or one of std's
/// own dependencies. The checker does not know about privacy and may suggest one.
fn private_std(name: &str) -> bool {
    name.starts_with(STD) && (owner(name).is_some() || transitive(name))
}

/// `ds`, the checker's diagnostics against `env`, with each `resolve.unknown_*` whose name std
/// has (or nearly has) hinted at the std name and the `use` that reaches it. A checker hint at a
/// private std name is dropped: following it would only give `resolve.private`.
pub(crate) fn with_std_hints(env: &Env, ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    if !ds.iter().any(|d| unknown_kind(&d.code).is_some()) {
        return ds;
    }
    let scope = Scope::from_env(env);
    ds.into_iter()
        .map(|mut d| {
            let hint = unknown_kind(&d.code)
                .zip(unknown_in(&d))
                .and_then(|(k, x)| std_hint(&scope, k, x, d.hint.as_deref()));
            if hint.is_some()
                || d.hint
                    .as_deref()
                    .and_then(suggested)
                    .is_some_and(private_std)
            {
                d.hint = hint;
            }
            d
        })
        .collect()
}

/// A hint naming the std names of `kind` that `unknown` probably meant, or `None` to keep the
/// diagnostic's `current` hint. Candidates are std's current public names (no `internal`
/// segment, none of std's own dependencies). Matches, in order, at most 3:
/// 1. a qualified `unknown` whose last segment is a std name's (`strng.split`), closest
///    namespace first. A bare one is not tried: a std name ending in it would have resolved.
/// 2. `M-REST` or `M.REST` where std has `M.REST` (`string-split`);
/// 3. the closest std name by spelling, unless `current` already suggests a better non-std
///    name (a mistyped local, say).
pub(crate) fn std_hint(
    names: &Scope,
    kind: NameKind,
    unknown: &str,
    current: Option<&str>,
) -> Option<String> {
    let cands: Vec<&str> = names
        .names(kind)
        .all
        .iter()
        .map(String::as_str)
        .filter(|n| n.starts_with(STD) && *n != unknown && !private_std(n))
        .collect();
    let mut hits: Vec<&str> = Vec::new();
    let ns = namespace_of(unknown);
    if !ns.is_empty() {
        let last = last_segment(unknown);
        let mut same: Vec<&str> = cands
            .iter()
            .copied()
            .filter(|c| last_segment(c) == last)
            .collect();
        same.sort_by_key(|c| {
            let module = namespace_of(c).strip_prefix(STD).unwrap_or("");
            alang_types::edit_distance(ns, module)
        });
        hits.extend(same);
    }
    for sep in ['-', '.'] {
        if let Some((m, rest)) = unknown.split_once(sep)
            && let Some(c) = cands.iter().find(|c| {
                c.strip_prefix(STD)
                    .and_then(|r| r.strip_prefix(m))
                    .and_then(|r| r.strip_prefix('.'))
                    == Some(rest)
            })
        {
            hits.push(c);
        }
    }
    if current.is_none_or(|h| h.starts_with(&format!("did you mean `{STD}")))
        && let Some(c) = alang_types::suggest(unknown, cands.iter().copied())
    {
        hits.push(c);
    }
    let mut seen = BTreeSet::new();
    hits.retain(|h| seen.insert(*h));
    hits.truncate(3);
    if hits.is_empty() {
        return None;
    }
    let each: Vec<String> = hits
        .iter()
        .map(|n| {
            let module = &namespace_of(n)["lib.".len()..];
            format!(
                "`{n}`: add `(use {module})` and write `{}`",
                last_segment(n)
            )
        })
        .collect();
    Some(format!("std has {}", each.join("; ")))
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

    /// `form` printed by `display_source`, and whether reading the text back gives `form`.
    fn round_trip(s: &Scope, name: &str, src: &str) -> (String, Result<bool, String>) {
        let form = parse_forms(src).unwrap().remove(0);
        let text = display_source(s, name, &form);
        let b = parse_batch(&text).unwrap();
        let ns = b.directives.namespace.clone().unwrap_or_default();
        let back = match qualify_binders(&ns, b.forms) {
            Ok(f) => f,
            Err(e) => return (text, Err(e[0].code.clone())),
        };
        let mut s = s.clone();
        for (k, n) in binder_names(&back) {
            s.add(k, n);
        }
        let back = match Resolver::new(&s, &b.directives).unwrap().resolve_refs(back) {
            Ok(f) => f,
            Err(e) => return (text, Err(e[0].code.clone())),
        };
        (text, Ok(back[0] == form))
    }

    #[test]
    fn a_hidden_root_name_is_printed_at_the_root() {
        let s = scope(&["map", "app.map"], &[], &[]);
        let (text, back) = round_trip(&s, "app.main", "(def app.main (fn (x) (map x)))");
        assert_eq!(text, "(def app.main (fn (x) (map x)))");
        assert_eq!(back, Ok(true));
        let s = scope(&[], &["geo.Option"], &[]);
        let (text, back) = round_trip(&s, "geo.f", "(def geo.f (the (Option Int) 1))");
        assert_eq!(text, "(def geo.f (the (Option Int) 1))");
        assert_eq!(back, Ok(true));
        let s = scope(&["geo.+"], &[], &[]);
        let (text, back) = round_trip(&s, "geo.f", "(def geo.f (+ 1 2))");
        assert_eq!(text, "(def geo.f (+ 1 2))");
        assert_eq!(back, Ok(true));
        // Other names in the form are still shortened at the root.
        let s = scope(&["map", "app.map", "app.util.go"], &[], &[]);
        let (text, back) = round_trip(&s, "app.main", "(def app.main (app.util.go map))");
        assert_eq!(text, "(def app.main (go map))");
        assert_eq!(back, Ok(true));
    }

    #[test]
    fn display_source_sees_the_forms_own_binders() {
        let s = scope(&["text.big"], &[], &[]);
        let (text, back) = round_trip(&s, "geo.big", "(def geo.big (fn (x) (text.big x)))");
        assert_eq!(text, "(namespace geo)\n(def big (fn (x) (text.big x)))");
        assert_eq!(back, Ok(true));
    }

    #[test]
    fn two_uses_of_one_namespace_are_not_ambiguous() {
        let s = scope(&["std.list.map"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(None, &["list", "std.list"]), "map"),
            Ok("std.list.map".into())
        );
    }

    #[test]
    fn dotted_constructor_binders_are_relative_to_the_batch_namespace() {
        let b = parse_batch("(namespace app)\n(data geo.Shape (geo.Circle Float) (Square Float))")
            .unwrap();
        assert_eq!(
            qualify_binders("app", b.forms).unwrap()[0]
                .to_sexpr()
                .to_string(),
            "(data app.geo.Shape (app.geo.Circle Float) (app.geo.Square Float))"
        );
        let b = parse_batch("(namespace app)\n(data geo.Shape (other.Circle Float))").unwrap();
        assert_eq!(
            qualify_binders("app", b.forms).unwrap_err()[0].code,
            "resolve.ctor_namespace"
        );
    }

    #[test]
    fn a_private_name_written_in_full_is_private() {
        let s = scope(&["m.internal.h", "q.m.internal.h"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(Some("q.m"), &[]), "m.internal.h"),
            Err("resolve.private".into())
        );
        // Its own namespace's `internal.h` is still found.
        assert_eq!(
            res(&s, &dirs(Some("q.m"), &[]), "internal.h"),
            Ok("q.m.internal.h".into())
        );
    }

    #[test]
    fn only_a_namespace_segment_named_internal_makes_a_name_private() {
        let s = scope(&["m.internal", "internal"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(None, &[]), "m.internal"),
            Ok("m.internal".into())
        );
        assert_eq!(
            res(&s, &dirs(Some("x"), &[]), "internal"),
            Ok("internal".into())
        );
        assert_eq!(owner("m.internal"), None);
        assert_eq!(owner("m.internal.h"), Some("m".into()));
    }

    #[test]
    fn internal_types_and_constructors_are_private() {
        let s = scope(&[], &["m.internal.T"], &["m.internal.K"]);
        let r = Resolver::new(&s, &dirs(None, &[])).unwrap();
        assert_eq!(
            r.resolve(NameKind::Ctor, "K").unwrap_err().code,
            "resolve.private"
        );
        assert_eq!(
            r.resolve(NameKind::Type, "T").unwrap_err().code,
            "resolve.private"
        );
    }

    #[test]
    fn a_law_in_a_namespace_is_namespaced() {
        let b =
            parse_batch("(namespace geo)\n(def f (fn (x) x))\n(law f-id (fn (x) (eq (f x) x)))")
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
        assert_eq!(
            forms[1].to_sexpr().to_string(),
            "(law geo.f-id (fn (x) (eq (geo.f x) x)))"
        );
        assert_eq!(
            display_source(&s, "geo.f-id", &forms[1]),
            "(namespace geo)\n(law f-id (fn (x) (eq (f x) x)))"
        );
    }

    #[test]
    fn using_an_internal_namespace_from_outside_finds_only_private_names() {
        let s = scope(&["m.internal.h"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(None, &["m.internal"]), "h"),
            Err("resolve.private".into())
        );
        assert_eq!(
            res(&s, &dirs(Some("m"), &["m.internal"]), "h"),
            Ok("m.internal.h".into())
        );
    }

    #[test]
    fn a_use_suffix_skips_libraries_own_dependencies() {
        let s = scope(&["lib.a.lib.b.deep", "lib.a.top"], &[], &[]);
        assert_eq!(
            res(&s, &dirs(None, &["b"]), "deep"),
            Err("resolve.unknown_namespace".into())
        );
        assert_eq!(
            res(&s, &dirs(None, &["lib.a.lib.b"]), "deep"),
            Ok("lib.a.lib.b.deep".into())
        );
        assert_eq!(res(&s, &dirs(None, &["a"]), "top"), Ok("lib.a.top".into()));
    }

    #[test]
    fn the_tail_index_finds_what_a_scan_would() {
        let names: Names = ["geo.+.", "a.b.go", "go", "x.go", "x.ago"]
            .into_iter()
            .map(String::from)
            .collect();
        let found = |x: &str| names.ending_in(x).cloned().collect::<Vec<_>>();
        assert_eq!(found("+."), ["geo.+."]);
        assert_eq!(found("b.go"), ["a.b.go"]);
        assert_eq!(found("go"), ["a.b.go", "x.go"]);
        assert!(found("o").is_empty());
    }

    /// A small fake std: what `std_hint` sees in an image with std installed.
    fn fake_std() -> Scope {
        scope(
            &[
                "lib.std.list.map",
                "lib.std.list.length",
                "lib.std.string.split",
                "lib.std.string.internal.split-at",
                "lib.std.lib.dep.split",
                "app.size",
            ],
            &["lib.std.map.Map"],
            &[],
        )
    }

    fn hint(x: &str, current: Option<&str>) -> Option<String> {
        std_hint(&fake_std(), NameKind::Term, x, current)
    }

    #[test]
    fn std_hints_name_the_std_name_and_its_use() {
        let split = "std has `lib.std.string.split`: add `(use std.string)` and write `split`";
        assert_eq!(hint("string-split", None).as_deref(), Some(split));
        assert_eq!(hint("strng.split", None).as_deref(), Some(split));
        assert_eq!(
            hint("lenght", Some("did you mean `lib.std.list.length`?")).as_deref(),
            Some("std has `lib.std.list.length`: add `(use std.list)` and write `length`")
        );
        assert_eq!(
            std_hint(&fake_std(), NameKind::Type, "Mapp", None).as_deref(),
            Some("std has `lib.std.map.Map`: add `(use std.map)` and write `Map`")
        );
    }

    #[test]
    fn std_hints_leave_other_unknowns_alone() {
        // Nothing in std is near it.
        assert_eq!(hint("frobnicate", None), None);
        // Internal names and std's own dependencies are never suggested.
        assert_eq!(hint("split-at", None), None);
        assert_eq!(hint("string.split-at", None), None);
        assert_eq!(
            hint("dep.split", None).map(|h| h.contains("lib.dep")),
            Some(false)
        );
        // A full std name is not suggested to itself.
        assert_eq!(
            std_hint(&fake_std(), NameKind::Term, "lib.std.list.map", None),
            None
        );
        // Another kind's names are not candidates.
        assert_eq!(std_hint(&fake_std(), NameKind::Ctor, "Mapp", None), None);
        // A closer non-std suggestion (a mistyped local, say) is kept.
        assert_eq!(hint("lenght", Some("did you mean `lenhgt`?")), None);
        // A bare name: a std name ending in it would have resolved, so the last-segment rule
        // does not fire for it.
        assert_eq!(hint("size", None), None);
    }

    #[test]
    fn std_hints_closest_namespace_first_and_at_most_three() {
        let s = scope(
            &[
                "lib.std.array.map",
                "lib.std.list.map",
                "lib.std.option.map",
                "lib.std.result.map",
                "lib.std.set.map",
            ],
            &[],
            &[],
        );
        let h = std_hint(&s, NameKind::Term, "optoin.map", None).unwrap();
        assert!(h.starts_with("std has `lib.std.option.map`"), "{h}");
        assert_eq!(h.matches("; ").count(), 2, "{h}");
    }

    #[test]
    fn std_hints_replace_unknown_hints_through_define_and_typeof() {
        let mut c = crate::Codebase::open_in_memory().unwrap();
        c.define("(namespace lib.std.string.internal)\n(def split-at (fn (s) s))")
            .unwrap();
        c.define("(namespace lib.std.list)\n(def length (fn (xs) 0))\n(def map (fn (f xs) xs))")
            .unwrap();
        c.define("(namespace lib.std.string)\n(def split (fn (s sep) s))")
            .unwrap();
        let mut err = |src: &str| -> Diagnostic {
            let ds = c.define(src).unwrap_err();
            assert_eq!(ds.len(), 1, "{ds:?}");
            ds.into_iter().next().unwrap()
        };
        let d = err("(def f (fn (s) (string-split s \",\")))");
        assert_eq!(d.code, "resolve.unknown_var");
        let h = d.hint.unwrap();
        assert!(h.contains("`lib.std.string.split`"), "{h}");
        assert!(h.contains("`(use std.string)`"), "{h}");
        let h = err("(def f (fn (xs) (lenght xs)))").hint.unwrap();
        assert!(
            h.contains("`lib.std.list.length`") && h.contains("`(use std.list)`"),
            "{h}"
        );
        let h = err("(def f (fn (s) (strng.split s \",\")))").hint.unwrap();
        assert!(h.contains("`lib.std.string.split`"), "{h}");
        // No std candidate: today's hint, exactly.
        let d = err("(def f (fn (items) (length itms)))");
        assert_eq!(d.hint.as_deref(), Some("did you mean `items`?"));
        // The checker would suggest the internal name; it is dropped.
        let d = err("(def f (fn (s) (split-ta s)))");
        assert_eq!(d.hint, None);
        // The same through an eval/typeof check.
        let cx = c.eval_context().unwrap();
        let e = alang_syntax::parse_expr("(string-split \"a\" \",\")").unwrap();
        let ds = cx
            .check_expr(&cx.resolve_expr(&Directives::default(), &e).unwrap())
            .unwrap_err();
        assert!(
            ds[0]
                .hint
                .as_deref()
                .unwrap()
                .contains("`(use std.string)`"),
            "{ds:?}"
        );
    }
}
