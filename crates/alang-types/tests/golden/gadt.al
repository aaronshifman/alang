; Spec acceptance program A: a typed expression evaluator; plus existential types.
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(data Showable (MkShowable : (forall (a) (-> a (-> a String) Showable))))
;=> eval : (forall (t) (-> (Expr t) t))
(def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))))))
;=> prog : (Expr Int)
(def prog (If (BoolE true) (Add (Lit 1) (Lit 2)) (Lit 0)))
;=> result : Int
(def result (eval prog))
;=> eval-int : (-> (Expr Int) Int)
(def eval-int : (-> (Expr Int) Int) (fn (e) (match e ((Lit n) n) ((Add x y) (+ (eval-int x) (eval-int y))) ((If c a b) (if (eval c) (eval-int a) (eval-int b))))))
;=> describe : (-> Showable (! [io st exn div async] String))
(def describe (fn (s) (match s ((MkShowable x f) (f x)))))
;=> things : Showable
(def things (MkShowable 42 (fn (n) (show n))))
