use alang_syntax::*;

/// Spec acceptance program A, in canonical form.
const EXPR_PROGRAM: &str = "\
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))))))";

const LITERALS_PROGRAM: &str = "\
(def demo (let ((x 1) (s \"hi\") (c #\\space) (f 2.5)) (the Int (if true x 0))))
(def q (quote (+ 1 2)))
(def z (splice q))
(data Void)
(def k : (-> Unit) (fn () unit))
(def w (let ((_ (print 1))) 2))";

fn assert_round_trips(src: &str) {
    let ast = parse_program(src).unwrap();
    let printed = print_program(&ast);
    assert_eq!(printed, src);
    assert_eq!(parse_program(&printed).unwrap(), ast);
}

#[test]
fn gadt_program_round_trips() {
    assert_round_trips(EXPR_PROGRAM);
}

#[test]
fn literal_and_staging_program_round_trips() {
    assert_round_trips(LITERALS_PROGRAM);
}

#[test]
fn gadt_program_has_expected_shape() {
    let forms = parse_program(EXPR_PROGRAM).unwrap();
    let TopLevel::Data(d) = &forms[0] else {
        panic!("expected data")
    };
    assert_eq!(d.ctors.len(), 4);
    let TopLevel::Def(def) = &forms[1] else {
        panic!("expected def")
    };
    assert!(matches!(def.ann, Some(Type::Forall(..))));
    let Expr::Fn(params, body) = &def.body else {
        panic!("expected fn")
    };
    assert_eq!(params, &vec!["e".to_string()]);
    let Expr::Match(_, arms) = body.as_ref() else {
        panic!("expected match")
    };
    assert_eq!(arms.len(), 4);
}

#[test]
fn normalizes_formatting_and_drops_comments() {
    let messy = "; a list type\n\
                 (data (List a)\n   (Nil)   ; empty\n   (Cons a (List a)))\n\n\
                 (def length\n  (fn (xs)\n    (match xs\n      ((Nil) 0)\n      ((Cons _ r) (+ 1 (length r))))))\n";
    let canonical = "(data (List a) (Nil) (Cons a (List a)))\n\
                     (def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";
    assert_eq!(print_program(&parse_program(messy).unwrap()), canonical);
}

#[test]
fn deeply_nested_literal_round_trips() {
    // ~1000 levels of nesting, just under the reader limit. Debug-build frames are several KB per
    // level per phase, which exceeds the default 2 MB test-thread stack, so run on a bigger one.
    let n = 999;
    let src = format!("(def xs {}(Nil){})", "(Cons 1 ".repeat(n), ")".repeat(n));
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || assert_round_trips(&src))
        .unwrap()
        .join()
        .unwrap();
}
