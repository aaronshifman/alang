//! Spec §8: `print(parse(s)) == s`, checked from the AST side: for every valid AST,
//! `parse(print(ast)) == ast` and printing again yields identical text.

use alang_syntax::*;
use proptest::prelude::*;

fn valid_name(s: &str) -> bool {
    is_valid_symbol(s) && !KEYWORDS.contains(&s)
}

/// Value-variable names: valid symbols, not keywords, not starting with an uppercase letter.
fn var_name() -> impl Strategy<Value = String> {
    prop_oneof![
        4 => "[a-z][a-z0-9?!_-]{0,5}",
        1 => prop::sample::select(vec!["+", "-", "*", "eq?", "<=", "x1", "λ", "a.b", "->x"]).prop_map(String::from),
        1 => prop::collection::vec(prop::char::range('!', '~'), 1..5)
            .prop_map(|cs| cs.into_iter().collect::<String>()),
    ]
    .prop_filter("valid var name", |s| {
        valid_name(s) && !is_ctor_name(s) && is_var_name(s)
    })
}

/// Constructor and type-constructor names: start with an ASCII uppercase letter.
fn ctor_name() -> impl Strategy<Value = String> {
    "[A-Z][A-Za-z0-9?!_-]{0,5}".prop_filter("valid ctor name", |s| valid_name(s) && is_ctor_name(s))
}

/// Type variables: start with an ASCII lowercase letter, not a keyword.
fn tvar_name() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9_]{0,3}".prop_filter("valid type var", |s| valid_name(s) && is_type_var(s))
}

fn binder() -> impl Strategy<Value = String> {
    prop_oneof![4 => var_name(), 1 => Just("_".to_string())]
}

fn lit() -> impl Strategy<Value = Lit> {
    prop_oneof![
        prop_oneof![
            Just(INT_MIN),
            Just(INT_MAX),
            Just(0),
            Just(-1),
            INT_MIN..=INT_MAX
        ]
        .prop_map(Lit::Int),
        any::<f64>()
            .prop_filter("finite", |x| x.is_finite())
            .prop_map(Lit::Float),
        any::<String>().prop_map(Lit::Str),
        any::<char>().prop_map(Lit::Char),
        prop::collection::vec(any::<u8>(), 0..8).prop_map(Lit::Bytes),
        any::<bool>().prop_map(Lit::Bool),
        Just(Lit::Unit),
    ]
}

fn ty() -> impl Strategy<Value = Type> {
    let leaf = prop_oneof![
        tvar_name().prop_map(Type::Var),
        ctor_name().prop_map(|n| Type::Con(n, vec![])),
    ];
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop_oneof![
            (ctor_name(), prop::collection::vec(inner.clone(), 1..3))
                .prop_map(|(n, args)| Type::Con(n, args)),
            (prop::collection::vec(inner.clone(), 0..3), inner.clone())
                .prop_map(|(args, res)| Type::Fun(args, Box::new(res))),
            (prop::collection::vec(tvar_name(), 1..3), inner)
                .prop_map(|(vs, body)| Type::Forall(vs, Box::new(body))),
        ]
    })
}

fn pattern() -> impl Strategy<Value = Pattern> {
    let leaf = prop_oneof![
        Just(Pattern::Wild),
        var_name().prop_map(Pattern::Var),
        // No float patterns.
        prop_oneof![
            prop_oneof![Just(INT_MIN), Just(INT_MAX), INT_MIN..=INT_MAX].prop_map(Lit::Int),
            any::<String>().prop_map(Lit::Str),
            any::<char>().prop_map(Lit::Char),
            any::<bool>().prop_map(Lit::Bool),
            Just(Lit::Unit),
        ]
        .prop_map(Pattern::Lit),
    ];
    leaf.prop_recursive(3, 16, 3, |inner| {
        (ctor_name(), prop::collection::vec(inner, 0..3)).prop_map(|(n, ps)| Pattern::Ctor(n, ps))
    })
}

/// A typed hole (TH1), `?` or `?name`; `expr` numbers them.
fn hole() -> impl Strategy<Value = Hole> {
    proptest::option::of("[a-z][a-z0-9_]{0,4}".prop_filter("hole name", |s| is_var_name(s)))
        .prop_map(|name| Hole { name, index: 0 })
}

/// Expressions, holes numbered in pre-order as `expr_from` numbers them.
fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        4 => lit().prop_map(Expr::Lit),
        4 => var_name().prop_map(Expr::Var),
        1 => hole().prop_map(Expr::Hole),
    ];
    leaf.prop_recursive(4, 48, 3, |inner| {
        let bx = |e: Expr| Box::new(e);
        prop_oneof![
            (ctor_name(), prop::collection::vec(inner.clone(), 0..3))
                .prop_map(|(n, args)| Expr::Ctor(n, args)),
            (inner.clone(), prop::collection::vec(inner.clone(), 0..3))
                .prop_map(|(f, args)| Expr::App(Box::new(f), args)),
            (prop::collection::vec(binder(), 0..3), inner.clone())
                .prop_map(|(ps, b)| Expr::Fn(ps, Box::new(b))),
            (
                prop::collection::vec((binder(), inner.clone()), 1..3),
                inner.clone()
            )
                .prop_map(|(bs, b)| Expr::Let(bs, Box::new(b))),
            (inner.clone(), inner.clone(), inner.clone()).prop_map(move |(c, t, e)| Expr::If(
                bx(c),
                bx(t),
                bx(e)
            )),
            (
                inner.clone(),
                prop::collection::vec(
                    (pattern(), inner.clone()).prop_map(|(pat, rhs)| Arm { pat, rhs }),
                    1..3
                )
            )
                .prop_map(|(s, arms)| Expr::Match(Box::new(s), arms)),
            (ty(), inner.clone()).prop_map(|(t, e)| Expr::The(Box::new(t), Box::new(e))),
            inner.clone().prop_map(|e| Expr::Quote(Box::new(e))),
            inner.prop_map(|e| Expr::Splice(Box::new(e))),
        ]
    })
    .prop_map(|mut e| {
        number_holes(&mut e);
        e
    })
}

fn ctor_decl() -> impl Strategy<Value = CtorDecl> {
    prop_oneof![
        (ctor_name(), prop::collection::vec(ty(), 0..3))
            .prop_map(|(name, fields)| CtorDecl::Plain { name, fields }),
        (ctor_name(), ty()).prop_map(|(name, sig)| CtorDecl::Gadt { name, sig }),
    ]
}

fn toplevel() -> impl Strategy<Value = TopLevel> {
    prop_oneof![
        (var_name(), proptest::option::of(ty()), expr())
            .prop_map(|(name, ann, body)| TopLevel::Def(DefDecl { name, ann, body })),
        (
            ctor_name(),
            prop::collection::vec(tvar_name(), 0..3),
            any::<bool>(),
            proptest::option::of(var_name()),
            proptest::option::of(var_name()),
            prop::collection::vec(ctor_decl(), 0..3)
        )
            .prop_map(
                |(name, params, opaque, generate_via, canonical_via, ctors)| {
                    TopLevel::Data(DataDecl {
                        name,
                        params,
                        options: DataOptions {
                            opaque,
                            generate_via,
                            canonical_via,
                        },
                        ctors,
                    })
                }
            ),
    ]
}

fn distinct<'a>(names: impl IntoIterator<Item = &'a String>) -> bool {
    let mut seen = std::collections::HashSet::new();
    names.into_iter().all(|n| seen.insert(n))
}

/// `expr()` plus the forms it doesn't generate: `letrec` and `handle` (PP1).
fn rich_expr() -> impl Strategy<Value = Expr> {
    let fun = (prop::collection::vec(binder(), 0..3), expr())
        .prop_map(|(ps, b)| Expr::Fn(ps, Box::new(b)));
    let letrec =
        (
            prop::collection::vec(
                (var_name(), proptest::option::of(ty()), fun)
                    .prop_map(|(name, ann, value)| RecBind { name, ann, value }),
                1..3,
            )
            .prop_filter("distinct names", |bs| distinct(bs.iter().map(|b| &b.name))),
            expr(),
        )
            .prop_map(|(binds, body)| Expr::LetRec(Box::new(LetRec { binds, body })));
    let clause = (
        var_name(),
        prop::collection::vec(var_name(), 0..2),
        var_name(),
        expr(),
    )
        .prop_filter("distinct binders", |(_, ps, k, _)| {
            distinct(ps.iter().chain([k]))
        })
        .prop_map(|(op, params, resume, body)| Clause {
            op,
            params,
            resume,
            body,
        });
    let handle = (
        expr(),
        prop::collection::vec(clause, 0..3)
            .prop_filter("distinct ops", |cs| distinct(cs.iter().map(|c| &c.op))),
        proptest::option::of(
            (var_name(), expr()).prop_map(|(param, body)| RetClause { param, body }),
        ),
    )
        .prop_map(|(body, clauses, ret)| Expr::Handle(Box::new(Handle { body, clauses, ret })));
    prop_oneof![3 => expr(), 1 => letrec, 1 => handle].prop_map(|mut e| {
        number_holes(&mut e);
        e
    })
}

/// A law: holes go only in definition bodies.
fn law() -> impl Strategy<Value = LawDecl> {
    (
        plain_name(),
        rich_expr().prop_filter("no holes", |e| holes_in(e).is_empty()),
    )
        .prop_map(|(name, body)| LawDecl { name, body })
}

/// Law, spec and property names: plain lowercase words.
fn plain_name() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9-]{0,5}".prop_filter("valid plain name", |s| valid_name(s) && is_var_name(s))
}

/// Every form kind `pretty_form` has its own layout for, plus the generic ones.
fn form() -> impl Strategy<Value = Form> {
    let no_holes = |e: &Expr| holes_in(e).is_empty();
    let fun_ty = (prop::collection::vec(ty(), 0..3), ty())
        .prop_map(|(args, res)| Type::Fun(args, Box::new(res)));
    let effect = (
        ctor_name(),
        prop::collection::vec(tvar_name(), 0..2),
        prop::collection::vec(
            (var_name(), fun_ty).prop_map(|(name, sig)| OpDecl { name, sig }),
            0..3,
        ),
        prop::collection::vec(law(), 0..2),
    )
        .prop_map(|(name, params, ops, mut laws)| {
            // Law names are unique within an effect.
            for (i, l) in laws.iter_mut().enumerate() {
                l.name = format!("{}-l{i}", l.name);
            }
            TopLevel::Effect(EffectDecl {
                name,
                params,
                ops,
                laws,
            })
        });
    let spec = (
        plain_name(),
        ty(),
        prop::collection::vec(
            (plain_name(), expr().prop_filter("no holes", no_holes))
                .prop_map(|(name, body)| RequiresDecl { name, body }),
            0..2,
        ),
        prop::collection::vec(
            (plain_name(), expr().prop_filter("no holes", no_holes))
                .prop_map(|(name, body)| PropDecl { name, body }),
            1..3,
        ),
    )
        .prop_map(|(name, ty, mut requires, mut props)| {
            // Row names are unique within a spec.
            for (i, r) in requires.iter_mut().enumerate() {
                r.name = format!("{}-r{i}", r.name);
            }
            for (i, p) in props.iter_mut().enumerate() {
                p.name = format!("{}-p{i}", p.name);
            }
            Form::Spec(SpecDecl {
                name,
                ty,
                requires,
                props,
            })
        });
    let def = (var_name(), proptest::option::of(ty()), rich_expr())
        .prop_map(|(name, ann, body)| TopLevel::Def(DefDecl { name, ann, body }));
    let refines = (
        plain_name(),
        var_name(),
        var_name(),
        proptest::option::of((var_name(), proptest::option::of(var_name()))),
    )
        .prop_map(|(name, imp, model, via)| {
            let (via, when) = match via {
                Some((v, w)) => (Some(v), w),
                None => (None, None),
            };
            Form::Refines(RefinesDecl {
                name,
                imp,
                model,
                via,
                when,
            })
        });
    let assume = var_name().prop_map(|name| Form::AssumeTotal(AssumeDecl { name }));
    let effect_law = (ctor_name(), law())
        .prop_map(|(effect, law)| Form::EffectLaw(EffectLawDecl { effect, law }));
    let conforms = (var_name(), ctor_name(), proptest::option::of(plain_name())).prop_map(
        |(handler, effect, law)| {
            Form::Conforms(ConformsDecl {
                handler,
                effect,
                law,
            })
        },
    );
    prop_oneof![
        3 => def.prop_map(Form::Top),
        1 => toplevel().prop_map(Form::Top),
        1 => effect.prop_map(Form::Top),
        1 => law().prop_map(Form::Law),
        1 => spec,
        1 => refines,
        1 => assume,
        1 => effect_law,
        1 => conforms,
    ]
}

/// The text's tokens: parens and brackets, and atoms (strings, chars, bytes and symbols kept
/// whole), each with its column.
fn tokens(line: &str) -> Vec<(usize, String)> {
    let cs: Vec<char> = line.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < cs.len() {
        let start = i;
        match cs[i] {
            ' ' => {
                i += 1;
                continue;
            }
            '(' | ')' | '[' | ']' => i += 1,
            '"' => i = string_end(&cs, i + 1),
            '#' if cs.get(i + 1) == Some(&'x') && cs.get(i + 2) == Some(&'"') => {
                i = string_end(&cs, i + 3)
            }
            '#' if cs.get(i + 1) == Some(&'\\') => {
                i += 3;
                while i < cs.len() && !" ()[]".contains(cs[i]) {
                    i += 1;
                }
            }
            _ => {
                while i < cs.len() && !" ()[]".contains(cs[i]) {
                    i += 1;
                }
            }
        }
        out.push((start, cs[start..i.min(cs.len())].iter().collect()));
    }
    out
}

/// The index just past the closing quote of a string whose body starts at `i`.
fn string_end(cs: &[char], mut i: usize) -> usize {
    while i < cs.len() && cs[i] != '"' {
        i += if cs[i] == '\\' { 2 } else { 1 };
    }
    i + 1
}

/// A line over the width is allowed only when nothing on it could have moved down: past its
/// indent and before its closing parens it is opening parens, the headers the layout keeps on
/// one line (keywords with their first argument, `NAME :` before a signature, a `fn` and its
/// parameter list) and one last atom that doesn't fit; or it is a `data` header with its
/// options and nothing else.
fn overflow_is_forced(line: &str) -> bool {
    let toks = tokens(line);
    if is_data_header(&toks) {
        return true;
    }
    let mut end = toks.len();
    while end > 0 && matches!(toks[end - 1].1.as_str(), ")" | "]") {
        end -= 1;
    }
    let body: Vec<&str> = toks[..end].iter().map(|(_, t)| t.as_str()).collect();
    let paren = |t: &str| matches!(t, "(" | "[" | ")" | "]");
    let keyword = |t: &str| {
        matches!(
            t,
            "def" | "law" | "spec" | "effect" | "if" | "match" | "handle" | "let" | "letrec"
        )
    };
    let atoms: Vec<(usize, &str)> = body
        .iter()
        .enumerate()
        .filter(|(_, t)| !paren(t))
        .map(|(i, t)| (i, *t))
        .collect();
    for (k, &(i, a)) in atoms.iter().enumerate().take(atoms.len().saturating_sub(1)) {
        // `fn (PARAMS…`: the parameter list runs to the end of the line.
        if a == "fn" {
            return body.get(i + 1) == Some(&"(") && body[i + 2..].iter().all(|t| !paren(t));
        }
        if !(keyword(a) || a == ":" || atoms[k + 1].1 == ":") {
            return false;
        }
    }
    true
}

/// `(data HEAD OPTION…` with nothing else on the line but, when there are no constructors, the
/// closing paren: the header and its options never break.
fn is_data_header(toks: &[(usize, String)]) -> bool {
    let t: Vec<&str> = toks.iter().map(|(_, t)| t.as_str()).collect();
    let [open, data, rest @ ..] = t.as_slice() else {
        return false;
    };
    if (*open, *data) != ("(", "data") {
        return false;
    }
    // HEAD: `NAME` or `(NAME PARAM…)`.
    let mut rest = match rest {
        ["(", more @ ..] => match more.iter().position(|t| *t == ")") {
            Some(p) => &more[p + 1..],
            None => return false,
        },
        [name, more @ ..] if !matches!(*name, "(" | ")") => more,
        _ => return false,
    };
    loop {
        rest = match rest {
            [] | [")"] => return true,
            ["(", "opaque", ")", more @ ..] => more,
            ["(", "generate-via" | "canonical-via", _, ")", more @ ..] => more,
            _ => return false,
        };
    }
}

proptest! {
    #[test]
    fn holes_are_numbered_one_to_n(e in expr()) {
        let indices: Vec<u32> = holes_in(&e).iter().map(|h| h.index).collect();
        let want: Vec<u32> = (1..=indices.len() as u32).collect();
        prop_assert_eq!(indices, want);
    }

    #[test]
    fn hole_spans_match_the_parsed_holes(e in expr()) {
        let printed = e.to_sexpr().to_string();
        let parsed = parse_expr(&printed).unwrap();
        let from_ast: Vec<String> = holes_in(&parsed)
            .iter()
            .map(|h| match &h.name {
                Some(n) => format!("?{n}"),
                None => "?".to_string(),
            })
            .collect();
        let from_text: Vec<String> = hole_spans(&printed)
            .unwrap()
            .iter()
            .map(|s| printed[s.start..s.end].to_string())
            .collect();
        prop_assert_eq!(from_ast, from_text);
    }

    #[test]
    fn program_round_trips(ast in prop::collection::vec(toplevel(), 0..4)) {
        let text = print_program(&ast);
        let reparsed = parse_program(&text)
            .map_err(|e| TestCaseError::fail(format!("{e:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &ast, "text: {}", text);
        prop_assert_eq!(print_program(&reparsed), text);
    }

    #[test]
    fn expr_round_trips(e in expr()) {
        let text = e.to_sexpr().to_string();
        let reparsed = parse_expr(&text)
            .map_err(|d| TestCaseError::fail(format!("{d:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &e, "text: {}", text);
        prop_assert_eq!(reparsed.to_sexpr().to_string(), text);
    }

    #[test]
    fn type_round_trips(t in ty()) {
        let text = t.to_sexpr().to_string();
        let reparsed = parse_type(&text)
            .map_err(|d| TestCaseError::fail(format!("{d:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &t, "text: {}", text);
        prop_assert_eq!(reparsed.to_sexpr().to_string(), text);
    }

    #[test]
    fn pretty_form_round_trips(f in form(), width in 0usize..100) {
        let text = pretty_form(&f, width);
        let reparsed = parse_forms(&text)
            .map_err(|e| TestCaseError::fail(format!("{e:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &vec![f.clone()], "text:\n{}", text);
        prop_assert_eq!(pretty_form(&reparsed[0], width), text);
    }

    #[test]
    fn pretty_form_at_unlimited_width_is_the_flat_text(f in form()) {
        prop_assert_eq!(pretty_form(&f, usize::MAX), f.to_sexpr().to_string());
    }

    #[test]
    fn pretty_form_lines_fit_unless_an_atom_forces_them(f in form(), w in 30usize..=WIDTH) {
        let text = pretty_form(&f, w);
        for line in text.lines() {
            prop_assert!(
                line.chars().count() <= w || overflow_is_forced(line),
                "line over {} columns:\n{}\n\nin:\n{}", w, line, text
            );
        }
    }
}
