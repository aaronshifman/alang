//! Name resolution (namespaces spec §4): rewriting the names a batch mentions to full names, and
//! back again, printing a full name as the shortest suffix that resolves to it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use alang_syntax::{
    AstPath, CtorDecl, Diagnostic, Directives, Expr, Form, KEYWORDS, Repair, TopLevel, Type,
    last_segment, namespace_of, qualify, segments,
};
use alang_types::{Env, Ty};

use crate::walk::{Site, map_expr, map_form, map_row, map_type};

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
    /// The constructors of opaque types, by full name (A9).
    opaque: BTreeMap<String, Opaque>,
}

/// What the scope knows about a constructor of an opaque type (A9).
#[derive(Debug, Clone)]
pub(crate) struct Opaque {
    /// The type's full name.
    pub ty: String,
    /// The namespace whose code (and whose `internal` namespaces' code) may use the constructor.
    pub home: String,
    /// The builders the refusal's hint names: `generate-via` first, then the definitions in
    /// `home` whose final result is the type, sorted, at most [`API_HINTED`] in all.
    pub api: Vec<String>,
}

/// How many definitions `resolve.opaque_ctor`'s hint names at most.
const API_HINTED: usize = 6;

/// The head of `t`'s final result, after peeling every arrow.
fn result_head(t: &Ty) -> Option<&str> {
    match t {
        Ty::Fun(_, _, r) => result_head(r),
        Ty::Con(n, _) => Some(n),
        _ => None,
    }
}

/// Whether code in namespace `code_ns` may use a constructor of an opaque type whose namespace
/// is `home`: `home` itself, `home.internal` and everything below it, but not `home.sub` (A9).
pub(crate) fn opaque_visible(home: &str, code_ns: &str) -> bool {
    let internal = qualify(home, "internal");
    code_ns == home || code_ns == internal || code_ns.starts_with(&format!("{internal}."))
}

fn opaque_err(ctor: &str, o: &Opaque) -> Diagnostic {
    let home = if o.home.is_empty() {
        "the root namespace".to_string()
    } else {
        format!("`{}`", o.home)
    };
    // The builders cover an expression; a pattern needs the namespace's other definitions.
    let hint = match o.api.as_slice() {
        [] => format!(
            "build and take apart `{}` with the definitions in {home}",
            o.ty
        ),
        api => {
            let api: Vec<String> = api.iter().map(|n| format!("`{n}`")).collect();
            let builders = match api.split_last() {
                Some((last, [])) => last.clone(),
                Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
                None => unreachable!("matched above"),
            };
            format!(
                "build `{}` with {builders}, and take it apart with the other definitions in {home}",
                o.ty
            )
        }
    };
    Diagnostic::new(
        "resolve.opaque_ctor",
        format!(
            "`{ctor}` is a constructor of the opaque type `{}`, so only code in {home} (or its \
             `internal` namespaces) can use it",
            o.ty
        ),
    )
    .hint(hint)
}

/// The opaque constructors the data types in `forms` (binders qualified, resolved under `d`
/// against `scope`) declare, for [`Scope::add_batch_opaque`]: a batch that declares an opaque
/// type and uses it outside the type's namespace is refused too. Their API is only `generate-via`,
/// since the batch's own functions are not checked yet.
pub(crate) fn batch_opaque(
    scope: &Scope,
    d: &Directives,
    forms: &[Form],
) -> Vec<(String, Option<Opaque>)> {
    let r = Resolver::new(scope, d).ok();
    let mut out = Vec::new();
    for f in forms {
        let Form::Top(TopLevel::Data(data)) = f else {
            continue;
        };
        let o = data.options.opaque.then(|| Opaque {
            ty: data.name.clone(),
            home: namespace_of(&data.name).to_string(),
            api: data
                .options
                .generate_via
                .iter()
                .map(|g| {
                    // A name that does not resolve is refused when the batch is checked; until
                    // then the hint shows it as written.
                    r.as_ref()
                        .and_then(|r| r.resolve(NameKind::Term, g).ok())
                        .unwrap_or_else(|| g.clone())
                })
                .collect(),
        });
        for c in &data.ctors {
            out.push((ctor_name(c).to_string(), o.clone()));
        }
    }
    out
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
        // An effect is a type-level name and its operations are terms (H4); an alias's
        // operations are named under the alias.
        let terms = env
            .globals
            .keys()
            .chain(env.ops.keys())
            .filter(current)
            .cloned()
            .collect();
        let types = env
            .types
            .keys()
            .chain(env.effect_decls.keys())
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
        // Keyed by type and home: a twin's constructors map to its canonical type, but live in
        // (and are usable from) the twin's own namespace, whose definitions are its builders.
        let mut apis: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
        let mut opaque = BTreeMap::new();
        for (c, (ty, _)) in env.ctors.iter().filter(|(c, _)| current(c)) {
            let Some(d) = env.data(ty).filter(|d| d.opaque) else {
                continue;
            };
            let home = namespace_of(c);
            let api = apis.entry((ty, home)).or_insert_with(|| {
                let mut api: Vec<String> = d.generate_via.iter().cloned().collect();
                // Only the globals under `home.`: the map is sorted, so they are one range.
                let prefix = if home.is_empty() {
                    String::new()
                } else {
                    format!("{home}.")
                };
                let rest = env
                    .globals
                    .range(prefix.clone()..)
                    .take_while(|(g, _)| g.starts_with(&prefix))
                    .filter(|(g, s)| {
                        current(g)
                            && namespace_of(g) == home
                            && Some(*g) != d.generate_via.as_ref()
                            && result_head(&s.ty) == Some(ty.as_str())
                    });
                api.extend(rest.map(|(g, _)| g.clone()));
                api.truncate(API_HINTED);
                api
            });
            opaque.insert(
                c.clone(),
                Opaque {
                    ty: ty.clone(),
                    home: home.to_string(),
                    api: api.clone(),
                },
            );
        }
        Scope {
            terms,
            types,
            ctors,
            fixed_terms: base.builtins.keys().cloned().collect(),
            fixed_types,
            fixed_ctors,
            opaque,
        }
    }

    /// Records whether each of a batch's constructors (from [`batch_opaque`]) belongs to an
    /// opaque type, replacing what the stored version said.
    pub fn add_batch_opaque(&mut self, ctors: Vec<(String, Option<Opaque>)>) {
        for (c, o) in ctors {
            match o {
                Some(o) => {
                    self.opaque.insert(c, o);
                }
                None => {
                    self.opaque.remove(&c);
                }
            }
        }
    }

    /// Whether some constructor in the scope belongs to an opaque type.
    pub fn has_opaque(&self) -> bool {
        !self.opaque.is_empty()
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
        let rel = |n: &str| crate::libs::relative(ns, n).unwrap_or(n).to_string();
        let opaque = self
            .opaque
            .iter()
            .filter_map(|(c, o)| {
                let c = crate::libs::relative(ns, c)?;
                // `ns` itself becomes the root.
                let home = if o.home == ns { "" } else { &rel(&o.home) };
                let o = Opaque {
                    ty: rel(&o.ty),
                    home: home.to_string(),
                    api: o.api.iter().map(|n| rel(n)).collect(),
                };
                Some((c.to_string(), o))
            })
            .collect();
        Scope {
            terms: strip(&self.terms),
            types: strip(&self.types),
            ctors: strip(&self.ctors),
            fixed_terms: self.fixed_terms.clone(),
            fixed_types: self.fixed_types.clone(),
            fixed_ctors: self.fixed_ctors.clone(),
            opaque,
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

// The visibility rules live in `alang_syntax::names`, shared with the checker's typed-hole
// candidates (TH1), which must offer only names the resolver lets the code use.
pub(crate) use alang_syntax::{owner, transitive, visible};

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
/// any binder, and must land in the type's namespace. An effect's operations follow the same
/// rule (`what` names the binder in the message).
fn ctor_binder(ns: &str, data: &str, n: &str, what: &str) -> Result<String, Diagnostic> {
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
        format!("the {what} `{full}` must be in the namespace of its type `{data}`"),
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
    qualify_binders_reserving(ns, forms, true)
}

/// `qualify_binders`, refusing a new name that ends in a built-in's (`reserved`) only when
/// `reserve`. Only migrate's re-install of an image's own library passes false (`install_trusted`):
/// the library's names were legal when it was written.
pub(crate) fn qualify_binders_reserving(
    ns: &str,
    forms: Vec<Form>,
    reserve: bool,
) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for f in forms {
        let root = qualify(ns, f.name());
        // A spec's (or an assumption's) target is an existing name, not a new one; an effect
        // law and a conforms name existing code too.
        let new_name = !matches!(
            f,
            Form::Spec(_) | Form::AssumeTotal(_) | Form::EffectLaw(_) | Form::Conforms(_)
        );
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
                Site::CtorBinder(data) => (ctor_binder(ns, data, n, "constructor")?, "constructor"),
                Site::OpBinder(eff) => (ctor_binder(ns, eff, n, "operation")?, "operation"),
                _ => return Ok(n.to_string()),
            };
            if new_name && reserve {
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
        // An effect is a type-level name; its operations are terms (H4).
        Form::Top(TopLevel::Effect(e)) => {
            out.push((NameKind::Type, e.name.clone()));
            for o in &e.ops {
                out.push((NameKind::Term, o.name.clone()));
            }
        }
        Form::Spec(_)
        | Form::Law(_)
        | Form::Refines(_)
        | Form::AssumeTotal(_)
        | Form::EffectLaw(_)
        | Form::Conforms(_) => {}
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

    /// `n` at `site` resolved, for code in namespace `code_ns`: the namespace of the form's
    /// binder, or the directive namespace for an expression (A9).
    fn site(&self, site: Site<'_>, n: &str, code_ns: &str) -> Result<String, Diagnostic> {
        match site {
            Site::Term => self.resolve(NameKind::Term, n),
            Site::Type => self.resolve(NameKind::Type, n),
            Site::Ctor => {
                let full = self.resolve(NameKind::Ctor, n)?;
                match self.scope.opaque.get(&full) {
                    Some(o) if !opaque_visible(&o.home, code_ns) => Err(opaque_err(&full, o)),
                    _ => Ok(full),
                }
            }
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
            let code_ns = namespace_of(&root);
            match map_form(&f, &mut |s, n, _| self.site(s, n, code_ns)) {
                Ok(f) => out.push(f),
                Err(ds) => errs.extend(ds.into_iter().map(|d| at_form(d, &root))),
            }
        }
        if errs.is_empty() { Ok(out) } else { Err(errs) }
    }

    /// `e` with every name it mentions resolved.
    pub fn resolve_expr(&self, e: &Expr) -> Result<Expr, Vec<Diagnostic>> {
        map_expr(e, &mut |s, n, _| self.site(s, n, &self.ns))
    }

    /// `t` with every type name it mentions resolved (`find` patterns, DX1 §3).
    pub fn resolve_type(&self, t: &Type) -> Result<Type, Vec<Diagnostic>> {
        crate::walk::map_type(t, &mut |s, n, _| self.site(s, n, &self.ns))
    }

    /// The shortest suffix of `full` (`full` included) that resolves back to it here with
    /// `locals` in scope, or `None` when none does. A proper suffix that is a keyword (`geo.do`'s
    /// `do`) never counts: it would read back as the keyword, so such a name is written longer.
    fn shortest(&self, kind: NameKind, full: &str, locals: &[String]) -> Option<String> {
        let segs = segments(full);
        for i in (0..segs.len()).rev() {
            let cand = segs[i..].join(".");
            if kind == NameKind::Term && locals.contains(&cand) {
                continue;
            }
            if i > 0 && KEYWORDS.contains(&cand.as_str()) {
                continue;
            }
            if self.resolve(kind, &cand).ok().as_deref() == Some(full) {
                return Some(cand);
            }
        }
        None
    }

    /// `form` (full names) as written in this resolver's namespace, with short names, and
    /// whether every reference and binder could be written so that it reads back. A reference
    /// that can't is left in full. So is a binder whose short name would be a keyword (`geo.do`
    /// under `(namespace geo)`): it reads back only in full, at the root.
    fn shorten_form(&self, form: &Form) -> (Form, bool) {
        let ok = std::cell::Cell::new(true);
        let short = |kind: NameKind, n: &str, locals: &[String]| -> String {
            self.shortest(kind, n, locals).unwrap_or_else(|| {
                ok.set(false);
                n.to_string()
            })
        };
        // `short`, unless it is a keyword that `n` merely ends in.
        let unless_keyword = |short: String, n: &str| -> String {
            if short != n && KEYWORDS.contains(&short.as_str()) {
                ok.set(false);
                n.to_string()
            } else {
                short
            }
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
                Site::DefBinder | Site::DataBinder => unless_keyword(relative(n), n),
                Site::CtorBinder(data) | Site::OpBinder(data)
                    if namespace_of(n) == namespace_of(data) =>
                {
                    unless_keyword(last_segment(n).to_string(), n)
                }
                Site::CtorBinder(_) | Site::OpBinder(_) | Site::Local => n.to_string(),
            })
        })
        .expect("shortening never fails");
        (form, ok.get())
    }

    /// The definition `full` as written here with `locals` in scope: its shortest suffix, or in
    /// full when none resolves back to it.
    pub(crate) fn short_term(&self, full: &str, locals: &[String]) -> String {
        self.shortest(NameKind::Term, full, locals)
            .unwrap_or_else(|| full.to_string())
    }

    /// A type printed with full names (a checker's report) as written here: each data type
    /// and user effect by its shortest suffix. Text that does not read as a type is kept.
    pub(crate) fn short_type_text(&self, text: &str) -> String {
        match alang_syntax::parse_type(text) {
            Ok(t) => map_type(&t, &mut |_, n, _| Ok(self.short_type_name(n)))
                .expect("shortening never fails")
                .to_sexpr()
                .to_string(),
            Err(d) => {
                debug_assert!(false, "a reported type does not read back: {text}: {d:?}");
                text.to_string()
            }
        }
    }

    /// `short_type_text` for an effect row (`[io (lib.std.state.State Int) | e]`).
    pub(crate) fn short_row_text(&self, text: &str) -> String {
        // Rows have no reader of their own: one is read as the row of an effectful type.
        match alang_syntax::parse_type(&format!("(! {text} Unit)")) {
            Ok(Type::Eff(row, _)) => map_row(&row, &mut |_, n, _| Ok(self.short_type_name(n)))
                .expect("shortening never fails")
                .to_sexpr()
                .to_string(),
            other => {
                debug_assert!(
                    false,
                    "a reported row does not read back: {text}: {other:?}"
                );
                text.to_string()
            }
        }
    }

    /// The data type or user effect `full` as written here (types have no local binders).
    fn short_type_name(&self, full: &str) -> String {
        self.shortest(NameKind::Type, full, &[])
            .unwrap_or_else(|| full.to_string())
    }
}

/// The resolver for code in namespace `ns` (`""` for the root) with no `use`s, or the root's
/// when `ns` has none.
pub(crate) fn resolver_in<'a>(scope: &'a Scope, ns: &str) -> Resolver<'a> {
    if !ns.is_empty() {
        let d = Directives {
            namespace: Some(ns.to_string()),
            uses: Vec::new(),
        };
        if let Ok(r) = Resolver::new(scope, &d) {
            return r;
        }
    }
    Resolver {
        scope,
        ns: String::new(),
        uses: Vec::new(),
    }
}

/// The `resolve.opaque_ctor` errors of `form`, already resolved (full names), against `scope`:
/// the constructors it uses of opaque types whose namespace its binder's is not (A9). Stored
/// forms are re-checked this way when their binder or a type they use moves or turns opaque.
pub(crate) fn opaque_violations(scope: &Scope, form: &Form) -> Vec<Diagnostic> {
    let root = form.name().to_string();
    let code_ns = namespace_of(&root);
    let mut errs = Vec::new();
    let mut seen = BTreeSet::new();
    map_form(form, &mut |site, n, _| {
        if let Site::Ctor = site
            && let Some(o) = scope.opaque.get(n)
            && !opaque_visible(&o.home, code_ns)
            && seen.insert(n.to_string())
        {
            errs.push(at_form(opaque_err(n, o), &root));
        }
        Ok(n.to_string())
    })
    .expect("checking names never fails");
    errs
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
            Site::DefBinder | Site::DataBinder | Site::CtorBinder(_) | Site::OpBinder(_) => None,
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
/// added to the scope, and the names it mentions resolved. Unless `reserve`, a name ending in a
/// built-in's is read back (`reserved` is skipped): for packing a mount, whose library migrate
/// may have kept with such a name (`install_trusted`).
pub(crate) fn read_back(
    scope: &Scope,
    source: &str,
    reserve: bool,
) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let batch = alang_syntax::parse_batch(source)?;
    let ns = batch.directives.namespace.clone().unwrap_or_default();
    let forms = qualify_binders_reserving(&ns, batch.forms, reserve)?;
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
/// hides, say), or a binder's short name would be a keyword (`geo.do`), the whole form is printed
/// at the root instead: no header, full binders. A form
/// that needs both its namespace's `internal` names and such a hidden root name has no spelling;
/// it is printed at the root, and reading it back fails with `resolve.private`.
pub(crate) fn display_source(scope: &Scope, name: &str, form: &Form) -> String {
    display_source_in(scope, name, form).0
}

/// `display_source`, with the namespace the text is written in: `name`'s when the text has its
/// header, `""` (the root) otherwise.
pub(crate) fn display_source_in(scope: &Scope, name: &str, form: &Form) -> (String, String) {
    let (shown, ns) = display_form_in(scope, name, form);
    (print_in(&shown, &ns), ns)
}

/// `form`'s text written in namespace `ns`, laid out by the pretty-printer: under a
/// `(namespace ns)` header, or bare at the root (`ns` empty).
pub(crate) fn print_in(form: &Form, ns: &str) -> String {
    let text = alang_syntax::pretty_form(form, alang_syntax::WIDTH);
    if ns.is_empty() {
        text
    } else {
        format!("(namespace {ns})\n{text}")
    }
}

/// `display_source_in` before printing: the form as `view` shows it (short names) and the
/// namespace its text is written in (`""` for the root).
pub(crate) fn display_form_in(scope: &Scope, name: &str, form: &Form) -> (Form, String) {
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
                return (short, ns.to_string());
            }
        }
    }
    let root = Resolver {
        scope,
        ns: String::new(),
        uses: Vec::new(),
    };
    (root.shorten_form(form).0, String::new())
}

/// Where std is mounted in every image. Hints are only given for std there: a std mounted
/// anywhere else (or a library's own copy under `lib.X.lib.std`) is not suggested.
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

/// std's current public names of `kind` in `env`: the candidates `std_suggestion` picks from.
fn std_names(env: &Env, kind: NameKind) -> Vec<&str> {
    let keys: Box<dyn Iterator<Item = &String>> = match kind {
        NameKind::Term => Box::new(env.globals.keys()),
        NameKind::Type => Box::new(env.types.keys()),
        NameKind::Ctor => Box::new(env.ctors.keys()),
    };
    keys.map(String::as_str)
        .filter(|n| n.starts_with(STD) && !n.contains('#') && !private_std(n))
        .collect()
}

/// `ds`, the checker's diagnostics against `env`, with each `resolve.unknown_*` whose name std
/// has (or nearly has) hinted at the std name and the `use` that reaches it. A checker hint at a
/// private std name on one of those is dropped: following it would only give `resolve.private`.
pub(crate) fn with_std_hints(env: &Env, ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    ds.into_iter()
        .map(|mut d| {
            // The type checker's own hints (alang-types errors.rs `unknown_name`, and both of
            // `let_names_itself`'s texts) start with one of these prefixes.
            let has_own_hint = d.hint.as_deref().is_some_and(|h| {
                h.starts_with("alang has no") || h.starts_with("a let binding can't see itself")
            });
            if has_own_hint {
                return d;
            }
            let Some(kind) = unknown_kind(&d.code) else {
                return d;
            };
            let unknown = unknown_in(&d).map(str::to_string);
            let hint = unknown
                .as_deref()
                .and_then(|x| std_suggestion(&std_names(env, kind), x, d.hint.as_deref()));
            if hint.is_some()
                || d.hint
                    .as_deref()
                    .and_then(suggested)
                    .is_some_and(private_std)
            {
                // The hint now names std's candidates, not the checker's one: the repair is a
                // rename to the one it names, if it names just one (W1b fixes). The checker's
                // own repair, if any, already reads the name as written.
                let from = match d.repair.as_deref() {
                    Some(Repair::Rename { from, .. }) => Some(from.clone()),
                    _ => unknown,
                };
                let (hint, only) = hint.unzip();
                d.hint = hint;
                d.repair = from
                    .zip(only.flatten())
                    .map(|(from, to)| Box::new(Repair::Rename { from, to }));
            }
            d
        })
        .collect()
}

/// What other languages call std's list functions (DX1 §2): rule 0 of `std_suggestion`.
/// `catch`/`try` are the checker's (alang-types `unknown_name`): `catch-fault` is a builtin.
const STD_ALIASES: &[(&str, &str)] = &[
    ("foldl", "lib.std.list.fold"),
    ("fold-left", "lib.std.list.fold"),
    ("reduce", "lib.std.list.fold"),
    ("foldr", "lib.std.list.fold-right"),
    ("list-map", "lib.std.list.map"),
    ("mapcar", "lib.std.list.map"),
];

/// A hint naming the std names among `cands` (`std_names`) that `unknown` probably meant, or
/// `None` to keep the diagnostic's `current` hint. Matches, deduplicated, at most 3:
/// 0. an alias other languages use (`STD_ALIASES`, `foldl` → `fold`), also written `list.X`;
/// 1. `M.REST` where std has `M.M-REST`, std's own naming (`map.get` → `lib.std.map.map-get`);
/// 2. `M-REST` or `M.REST` where std has `M.REST` (`string-split`).
///
/// Then the near misses, only when nothing above matched and `current` is not already a better
/// non-std suggestion (a builtin, a user name, a mistyped local); with one, an exact match
/// above follows it:
/// 3. a qualified `unknown` whose last segment is a std name's in a module spelled within 2
///    of its namespace (within 1 for a namespace of 3 chars or fewer; `strng.split`). A bare
///    one is not tried: a std name ending in it would have resolved.
///
/// Rules 1-4 read `unknown` without a leading `lib.std.` or `std.` (`std.string-split`).
/// 4. `M.REST` or `M-REST` for a std module `M`, with `REST` misspelled (`list.mapp`);
/// 5. the closest std name by spelling.
///
/// With the hint, the std name it offers when it offers just one (no better non-std
/// suggestion before it, no second std name): what a fix renames to (W1b fixes).
fn std_suggestion(
    cands: &[&str],
    unknown: &str,
    current: Option<&str>,
) -> Option<(String, Option<String>)> {
    let cands: Vec<&str> = cands.iter().copied().filter(|c| *c != unknown).collect();
    // The short names of std module `m`'s candidates, as written after `(use std.m)`.
    let in_module = |m: &str| -> Vec<&str> {
        let prefix = format!("{STD}{m}.");
        cands
            .iter()
            .filter_map(|c| c.strip_prefix(&prefix))
            .filter(|r| segments(r).len() == 1)
            .collect()
    };
    // Rules 1-4 read the name relative to std: `std.` is what the hint's `use` says to write.
    let written = unknown
        .strip_prefix(STD)
        .or_else(|| unknown.strip_prefix("std."))
        .unwrap_or(unknown);
    let splits: Vec<(&str, &str)> = ['.', '-']
        .into_iter()
        .filter_map(|sep| written.split_once(sep))
        .collect();
    let mut hits: Vec<String> = Vec::new();
    // 0. An alias, written bare or in its module (`list.foldl`), when std has its target.
    let bare = written.strip_prefix("list.").unwrap_or(written);
    if let Some((_, to)) = STD_ALIASES.iter().find(|(a, _)| *a == bare)
        && cands.contains(to)
    {
        hits.push(to.to_string());
    }
    for &(m, rest) in &splits {
        let shorts = in_module(m);
        let dashed = format!("{m}-{rest}");
        if shorts.contains(&dashed.as_str()) {
            hits.push(format!("{STD}{m}.{dashed}"));
        }
    }
    for &(m, rest) in &splits {
        if in_module(m).contains(&rest) {
            hits.push(format!("{STD}{m}.{rest}"));
        }
    }
    let better = current.is_some_and(|h| suggested(h).is_none_or(|n| !n.starts_with(STD)));
    if !better && hits.is_empty() {
        let ns = namespace_of(written);
        if !ns.is_empty() {
            // A short namespace is close to too many modules at distance 2 (`set` to `int`).
            let near = if ns.chars().count() <= 3 { 1 } else { 2 };
            let mut same: Vec<(usize, &str)> = cands
                .iter()
                .filter(|c| last_segment(c) == last_segment(written))
                .map(|c| {
                    let module = namespace_of(c).strip_prefix(STD).unwrap_or("");
                    (alang_types::edit_distance(ns, module), *c)
                })
                .filter(|(d, _)| *d <= near && *d < ns.chars().count())
                .collect();
            same.sort();
            hits.extend(same.into_iter().map(|(_, c)| c.to_string()));
        }
        for &(m, rest) in &splits {
            let shorts = in_module(m);
            let dashed = format!("{m}-{rest}");
            for q in [rest, dashed.as_str()] {
                if let Some(c) = alang_types::suggest(q, shorts.iter().copied()) {
                    hits.push(format!("{STD}{m}.{c}"));
                }
            }
        }
        if let Some(c) = alang_types::suggest(unknown, cands.iter().copied()) {
            hits.push(c.to_string());
        }
    }
    let mut seen = BTreeSet::new();
    hits.retain(|h| seen.insert(h.clone()));
    hits.truncate(3);
    if hits.is_empty() {
        return None;
    }
    let each: Vec<String> = hits
        .iter()
        .map(|n| {
            let ns = namespace_of(n);
            let module = ns.strip_prefix("lib.").unwrap_or(ns);
            format!(
                "`{n}`: add `(use {module})` and write `{}`",
                last_segment(n)
            )
        })
        .collect();
    let std = format!("std has {}", each.join("; "));
    Some(match current {
        Some(h) if better => (format!("{h} Or {std}"), None),
        _ => {
            let only = (hits.len() == 1).then(|| hits.swap_remove(0));
            (std, only)
        }
    })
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
    fn opaque_constructors_are_visible_in_their_namespace_and_its_internal_ones() {
        for (home, code, ok) in [
            ("geo", "geo", true),
            ("geo", "geo.internal", true),
            ("geo", "geo.internal.deep", true),
            ("geo", "geo.sub", false),
            ("geo", "geo.internalx", false),
            ("geo", "geox", false),
            ("geo", "", false),
            ("", "", true),
            ("", "internal.x", true),
            ("", "geo", false),
        ] {
            assert_eq!(opaque_visible(home, code), ok, "{home:?} from {code:?}");
        }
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
    fn a_name_ending_in_a_keyword_is_written_in_full() {
        // Its short name would read back as the keyword (Y1's `do`, `_`, a literal's `true`), so
        // the definition is printed at the root and references keep a longer suffix.
        let s = scope(&["geo.do", "geo._", "geo.true", "geo.sub.do"], &[], &[]);
        for (name, src) in [
            ("geo.do", "(def geo.do 1)"),
            ("geo._", "(def geo._ 1)"),
            ("geo.true", "(def geo.true 1)"),
            ("geo.sub.do", "(def geo.sub.do 1)"),
        ] {
            assert_eq!(
                round_trip(&s, name, src),
                (src.to_string(), Ok(true)),
                "{name}"
            );
        }
        let (text, back) = round_trip(
            &s,
            "geo.user",
            "(def geo.user (fn (x) (+ x (+ geo.do (+ geo.true geo.sub.do)))))",
        );
        assert_eq!(
            text,
            "(namespace geo)\n(def user (fn (x) (+ x (+ geo.do (+ geo.true sub.do)))))"
        );
        assert_eq!(back, Ok(true));
        let (text, back) = round_trip(&s, "fx.E", "(effect fx.E (fx.do : (-> Int)))");
        assert_eq!(text, "(effect fx.E (fx.do : (-> Int)))");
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

    /// A small fake std, as `std_names` gives it for terms.
    const FAKE_STD: &[&str] = &[
        "lib.std.list.append",
        "lib.std.list.length",
        "lib.std.list.map",
        "lib.std.map.map-get",
        "lib.std.map.map-put",
        "lib.std.array.array-map",
        "lib.std.int.min",
        "lib.std.string.split",
    ];

    /// `std_suggestion`'s hint alone.
    fn std_hint(cands: &[&str], unknown: &str, current: Option<&str>) -> Option<String> {
        std_suggestion(cands, unknown, current).map(|(h, _)| h)
    }

    fn hint(x: &str, current: Option<&str>) -> Option<String> {
        std_hint(FAKE_STD, x, current)
    }

    fn one(n: &str, module: &str, short: &str) -> String {
        format!("std has `{n}`: add `(use {module})` and write `{short}`")
    }

    #[test]
    fn std_hints_name_the_std_name_and_its_use() {
        let split = one("lib.std.string.split", "std.string", "split");
        assert_eq!(hint("string-split", None), Some(split.clone()));
        assert_eq!(hint("string.split", None), Some(split.clone()));
        assert_eq!(hint("strng.split", None), Some(split.clone()));
        assert_eq!(hint("string.splitt", None), Some(split.clone()));
        assert_eq!(hint("string-splt", None), Some(split));
        assert_eq!(
            hint("lenght", Some("did you mean `lib.std.list.length`?")),
            Some(one("lib.std.list.length", "std.list", "length"))
        );
        assert_eq!(
            hint("list.mapp", None),
            Some(one("lib.std.list.map", "std.list", "map"))
        );
        // std's own `M-REST` naming comes first.
        assert_eq!(
            hint("map.get", None),
            Some(one("lib.std.map.map-get", "std.map", "map-get"))
        );
        assert_eq!(
            hint("map.gett", None),
            Some(one("lib.std.map.map-get", "std.map", "map-get"))
        );
        // Written relative to std, as the hint's `use` suggests.
        for x in [
            "std.strng.split",
            "std.string.splt",
            "std.string-split",
            "lib.std.string-split",
        ] {
            assert_eq!(
                hint(x, None),
                Some(one("lib.std.string.split", "std.string", "split")),
                "{x}"
            );
        }
        assert_eq!(
            hint("array.map", None),
            Some(one("lib.std.array.array-map", "std.array", "array-map"))
        );
    }

    #[test]
    fn std_hints_for_types_and_constructors() {
        let types = ["lib.std.map.Map"];
        assert_eq!(
            std_hint(&types, "Mapp", None),
            Some(one("lib.std.map.Map", "std.map", "Map"))
        );
        let ctors = ["lib.std.list.Cons", "lib.std.list.Nil"];
        assert_eq!(
            std_hint(&ctors, "list.Cnos", None),
            Some(one("lib.std.list.Cons", "std.list", "Cons"))
        );
    }

    #[test]
    fn a_name_two_rules_find_is_hinted_once() {
        // `string.split` is both std's `M.REST` and a last-segment match in `string`.
        let h = hint("string.split", None).unwrap();
        assert_eq!(h.matches("lib.std.string.split").count(), 1, "{h}");
    }

    #[test]
    fn std_hints_leave_other_unknowns_alone() {
        // Nothing in std is near it.
        assert_eq!(hint("frobnicate", None), None);
        // A full std name is not suggested to itself.
        assert_eq!(hint("lib.std.list.map", None), None);
        // A namespace far from every std module that has the last segment.
        assert_eq!(hint("string.append", None), None);
        assert_eq!(hint("utl.split", None), None);
        // A short namespace must be within 1 of the module.
        assert_eq!(hint("set.min", None), None);
        assert_eq!(
            hint("it.min", None),
            Some(one("lib.std.int.min", "std.int", "min"))
        );
        // A better non-std suggestion (a builtin, a user name, a mistyped local) is kept.
        assert_eq!(hint("lenght", Some("did you mean `lenhgt`?")), None);
        assert_eq!(
            hint("strng.split", Some("did you mean `util.split`?")),
            None
        );
        // ... and an exact std match follows it.
        assert_eq!(
            hint("string.split", Some("did you mean `string-split2`?")),
            Some(format!(
                "did you mean `string-split2`? Or {}",
                one("lib.std.string.split", "std.string", "split")
            ))
        );
    }

    #[test]
    fn std_names_are_std_public_current_names_of_one_kind() {
        let mut env = Env::new();
        let s = alang_types::Scheme::mono(alang_types::Ty::Con("Int".into(), vec![]));
        for n in [
            "lib.std.string.split",
            "lib.std.string.internal.split-at",
            "lib.std.lib.dep.split",
            "lib.std.list.map#abc",
            "app.split",
        ] {
            env.globals.insert(n.to_string(), s.clone());
        }
        assert_eq!(std_names(&env, NameKind::Term), ["lib.std.string.split"]);
        assert!(std_names(&env, NameKind::Ctor).is_empty());
    }

    /// `bad` shares one letter with `gcd`: no hint (review R11).
    #[test]
    fn std_hints_skip_names_that_share_too_little() {
        let cands = ["lib.std.int.gcd", "lib.std.list.map", "lib.std.list.length"];
        assert_eq!(std_hint(&cands, "bad", None), None);
        assert!(std_hint(&cands, "lenght", None).is_some_and(|h| h.contains("list.length")));
    }

    #[test]
    fn std_hints_closest_namespace_first_and_at_most_three() {
        let cands = [
            "lib.std.lst.map",
            "lib.std.list.map",
            "lib.std.lis.map",
            "lib.std.lit.map",
            "lib.std.list2.map",
        ];
        let h = std_hint(&cands, "listt.map", None).unwrap();
        assert!(h.starts_with("std has `lib.std.list.map`"), "{h}");
        assert_eq!(h.matches("; ").count(), 2, "{h}");
    }

    #[test]
    fn std_hints_replace_unknown_hints_through_define_and_typeof() {
        let mut c = crate::Codebase::open_in_memory().unwrap();
        c.define("(namespace lib.std.string.internal)\n(def split-at (fn (s) s))")
            .unwrap();
        c.define(
            "(namespace lib.std.list)\n(def length (fn (xs) 0))\n(def map (fn (f xs) xs))\n\
             (def append (fn (xs ys) xs))",
        )
        .unwrap();
        c.define("(namespace lib.std.string)\n(def split (fn (s sep) s))")
            .unwrap();
        c.define("(namespace util)\n(def splat (fn (s) s))")
            .unwrap();
        let mut err = |src: &str| -> Diagnostic {
            let ds = c.define(src).unwrap_err();
            assert_eq!(ds.len(), 1, "{ds:?}");
            ds.into_iter().next().unwrap()
        };
        let split = one("lib.std.string.split", "std.string", "split");
        let d = err("(def f (fn (s) (string-split \",\" s)))");
        assert_eq!(d.code, "resolve.unknown_var");
        assert_eq!(d.hint, Some(split.clone()));
        assert_eq!(
            err("(def f (fn (xs) (lenght xs)))").hint,
            Some(one("lib.std.list.length", "std.list", "length"))
        );
        assert_eq!(
            err("(def f (fn (s) (strng.split \",\" s)))").hint,
            Some(split.clone())
        );
        // No std candidate, or a better one elsewhere: the checker's hint, exactly.
        let d = err("(def f (fn (items) (length itms)))");
        assert_eq!(d.hint.as_deref(), Some("did you mean `items`?"));
        let d = err("(def f (string.append \"a\" \"b\"))");
        assert_eq!(d.hint.as_deref(), Some("did you mean `string-append`?"));
        let d = err("(def f (utl.splat \"a\"))");
        assert_eq!(d.hint.as_deref(), Some("did you mean `util.splat`?"));
        // The checker would suggest the internal name; it is dropped.
        let d = err("(def f (fn (s) (split-ta s)))");
        assert_eq!(d.hint, None);
        // A law's body.
        let d = err("(law l (eq (string-split \"a\" \",\") \"a\"))");
        assert_eq!(d.hint, Some(split.clone()));
        // A refines' implementations.
        let d = err("(refines r string-split lib.std.string.split)");
        assert_eq!(d.code, "resolve.unknown_var", "{d:?}");
        assert_eq!(d.hint, Some(split.clone()));
        // The same through an eval/typeof check.
        let cx = c.eval_context().unwrap();
        let e = alang_syntax::parse_expr("(string-split \"a\" \",\")").unwrap();
        let ds = cx
            .check_expr(&cx.resolve_expr(&Directives::default(), &e).unwrap())
            .unwrap_err();
        assert_eq!(ds[0].hint, Some(split), "{ds:?}");
    }

    /// DX1 §2 (OPEN-3): what other languages call std's list functions.
    #[test]
    fn std_aliases_name_the_std_function_and_offer_it() {
        let cands = [
            "lib.std.list.fold",
            "lib.std.list.fold-right",
            "lib.std.list.map",
            "lib.std.list.any",
        ];
        for (x, to, short) in [
            ("foldl", "lib.std.list.fold", "fold"),
            ("fold-left", "lib.std.list.fold", "fold"),
            ("reduce", "lib.std.list.fold", "fold"),
            ("list.foldl", "lib.std.list.fold", "fold"),
            ("std.list.reduce", "lib.std.list.fold", "fold"),
            ("foldr", "lib.std.list.fold-right", "fold-right"),
            ("list-map", "lib.std.list.map", "map"),
            ("mapcar", "lib.std.list.map", "map"),
        ] {
            assert_eq!(
                std_suggestion(&cands, x, None),
                Some((one(to, "std.list", short), Some(to.to_string()))),
                "{x}"
            );
        }
        // The alias beats the checker's near-miss std name.
        assert_eq!(
            std_suggestion(&cands, "foldr", Some("did you mean `lib.std.list.fold`?")),
            Some((
                one("lib.std.list.fold-right", "std.list", "fold-right"),
                Some("lib.std.list.fold-right".to_string())
            ))
        );
        // A non-std suggestion (a local, a user name) comes first; the alias follows, no fix.
        assert_eq!(
            std_suggestion(&cands, "reduce", Some("did you mean `reducer`?")),
            Some((
                format!(
                    "did you mean `reducer`? Or {}",
                    one("lib.std.list.fold", "std.list", "fold")
                ),
                None
            ))
        );
        // No such std name: no alias.
        assert_eq!(std_suggestion(&["lib.std.list.map"], "foldl", None), None);
    }
}
