//! `patch` (W1b §2): replace the expression at a node path in a definition's or law's code,
//! as `view` shows it, then `update`.

use alang_syntax::{AstPath, Diagnostic, Expr, Form, TopLevel};

use crate::codebase::{Codebase, MIN_PREFIX, Updated, hash_ref, not_found, one, stored_form};
use crate::db::{Kind, MemberRef, get_name};
use crate::props::stored_prop_form;
use crate::resolve::{Scope, display_form_in, print_in};
use crate::view::load_view;

type Res<T> = Result<T, Vec<Diagnostic>>;

/// How many steps a `patch.bad_path` hint lists.
const HINT_STEPS: usize = 12;

impl Codebase {
    /// Replaces the expression at `path` in `name`'s code with `source` (one expression, as
    /// `view` writes it; holes allowed), then `update`s `name` with the result. `at`, a hash
    /// prefix as replies print it, must name `name`'s current member (`patch.stale`; one not
    /// written as replies print it is `patch.bad_at`).
    ///
    /// `path` starts with `name` or its last segment, then the steps errors print
    /// (`f/body/fn-body/else`); it must end on an expression.
    pub fn patch(
        &mut self,
        name: &str,
        path: &str,
        source: &str,
        at: Option<&str>,
    ) -> Res<Updated> {
        let new = alang_syntax::parse_expr(source).map_err(one)?;
        let (kind, current) = self.patchable(name).map_err(one)?;
        if let Some(at) = at {
            self.refuse_stale(name, current, at).map_err(one)?;
        }
        let steps = path_steps(name, path).map_err(one)?;
        if steps.first() != Some(&"body") {
            return Err(one(bad_path(name, path, name, &["body".into()])));
        }
        let scope = Scope::from_env(&load_view(&self.conn, &[]).map_err(one)?.env);
        let stored = match kind {
            Kind::Term => Form::Top(stored_form(&self.conn, kind, name).map_err(one)?),
            _ => stored_prop_form(&self.conn, kind, name).map_err(one)?,
        };
        let (mut shown, ns) = display_form_in(&scope, name, &stored);
        let body: &mut Expr = match &mut shown {
            Form::Top(TopLevel::Def(d)) => &mut d.body,
            Form::Law(l) => &mut l.body,
            // A `refines` law: its parts are names, not code.
            _ => {
                return Err(one(Diagnostic::new(
                    "patch.bad_path",
                    format!("`{name}` has no expression body to patch"),
                )
                .at_path(&AstPath::root(name))
                .hint("replace it with `update`")));
            }
        };
        let slot = alang_syntax::expr_at_path_mut(body, &steps[1..]).map_err(|b| {
            let reached = std::iter::once(name)
                .chain(steps[..1 + b.consumed].iter().copied())
                .collect::<Vec<_>>()
                .join("/");
            one(bad_path(name, path, &reached, &b.valid))
        })?;
        *slot = new;
        // An error's fix is an edit into `source`, the expression placed at `root` (W1b §3).
        let root = std::iter::once(name)
            .chain(steps.iter().copied())
            .collect::<Vec<_>>()
            .join("/");
        self.update_unfixed(name, &print_in(&shown, &ns))
            .map_err(|ds| crate::fix::with_patch_edit_fixes(&root, source, ds))
    }

    /// `name`'s kind and member, when it is a current definition or law.
    fn patchable(&self, name: &str) -> Result<(Kind, MemberRef), Diagnostic> {
        for kind in [Kind::Term, Kind::Law] {
            if let Some(m) = get_name(&self.conn, kind, name)? {
                return Ok((kind, m));
            }
        }
        for kind in Kind::ALL {
            if get_name(&self.conn, kind, name)?.is_some() {
                return Err(Diagnostic::new(
                    "patch.bad_path",
                    format!(
                        "`{name}` is {}; patch replaces code in a definition or a law",
                        kind_article(kind)
                    ),
                )
                .at_path(&AstPath::root(name))
                .hint("replace it with `update`"));
            }
        }
        Err(not_found(&self.conn, name))
    }

    /// `patch.stale` unless `at` (`[#]HEX[:N]`, as `hash_ref` reads it) names `current`;
    /// `patch.bad_at` when `at` is not such a reference.
    fn refuse_stale(&self, name: &str, current: MemberRef, at: &str) -> Result<(), Diagnostic> {
        let short = self.short_hash(&current.hash)?;
        let shown = if current.idx == 0 {
            short
        } else {
            format!("{short}:{}", current.idx)
        };
        let stale = |why: String| {
            Diagnostic::new("patch.stale", why)
                .at_path(&AstPath::root(name))
                .hint(format!(
                    "view the current code and patch that, or pass at: {shown}"
                ))
        };
        let Some((hex, idx)) = hash_ref(at) else {
            return Err(Diagnostic::new(
                "patch.bad_at",
                format!(
                    "`at` must be a hash prefix as results show it ({MIN_PREFIX}+ lowercase hex, \
                     `:N` for member N), not `{at}`"
                ),
            )
            .at_path(&AstPath::root(name))
            .hint(format!(
                "pass the hash `view` or `context` showed; `{name}` is now at: {shown}"
            )));
        };
        if current.hash.to_string().starts_with(hex) && idx == current.idx {
            return Ok(());
        }
        Err(stale(format!(
            "`{name}` is no longer at `{at}`: it is now `{shown}`"
        )))
    }
}

/// The segments of `path` after its name part (`name` or its last segment).
pub(crate) fn path_steps<'p>(name: &str, path: &'p str) -> Result<Vec<&'p str>, Diagnostic> {
    let short = alang_syntax::last_segment(name);
    for root in [name, short] {
        if let Some(rest) = path.strip_prefix(root).and_then(|r| r.strip_prefix('/')) {
            return Ok(rest.split('/').collect());
        }
    }
    let roots = if short == name {
        format!("`{name}/`")
    } else {
        format!("`{name}/` or `{short}/`")
    };
    Err(Diagnostic::new(
        "patch.bad_path",
        format!("`{path}` is not a path to an expression in `{name}`"),
    )
    .at_path(&AstPath::root(name))
    .hint(format!(
        "a path starts with {roots}, then steps such as `body/fn-body`; errors and \
         `debug_frames` print paths"
    )))
}

/// `patch.bad_path`, naming the deepest node reached (`at`) and the steps valid there.
fn bad_path(name: &str, path: &str, at: &str, valid: &[String]) -> Diagnostic {
    let mut list: Vec<&str> = valid.iter().map(String::as_str).take(HINT_STEPS).collect();
    if valid.len() > HINT_STEPS {
        list.push("…");
    }
    let steps = if list.is_empty() {
        "no expression below it".to_string()
    } else {
        list.join(", ")
    };
    Diagnostic::new(
        "patch.bad_path",
        format!("`{path}` is not a path to an expression in `{name}`"),
    )
    .at_path(&AstPath::root(at))
    .hint(format!(
        "under `{at}`: {steps}; errors and `debug_frames` print paths"
    ))
}

fn kind_article(kind: Kind) -> &'static str {
    match kind {
        Kind::Data => "a data type",
        Kind::Effect => "an effect",
        Kind::Spec => "a spec row",
        Kind::Law => "a law",
        Kind::Assumption => "an assumption",
        Kind::Term => "a definition",
    }
}
