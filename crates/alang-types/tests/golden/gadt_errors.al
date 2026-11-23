; GADT and existential errors.
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(data Showable (MkShowable : (forall (a) (-> a (-> a String) Showable))))
;!! type.gadt_bad_result Bad/ctor[0]/sig
(data (Bad t) (B : (-> Int Int)))
;!! type.gadt_needs_annotation untyped/body/fn-body/arm[0]/pat
(def untyped (fn (e) (match e ((Lit n) n) (_ 0))))
;!! type.skolem_escape leak/body/fn-body/arm[0]/rhs
(def leak (fn (s) (match s ((MkShowable x _) x))))
;!! type.mismatch wrong/body/arg[1]
(def wrong (Add (Lit 1) (BoolE true)))
;!! type.mismatch local/body/fn-body/arm[1]/rhs
(def local : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) 1) ((Add _ _) 0) ((If _ a _) (local a)))))
