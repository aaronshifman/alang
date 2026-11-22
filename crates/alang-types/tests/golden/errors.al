; One error per failing definition; failures do not cascade.
(data (List a) (Nil) (Cons a (List a)))
;!! type.mismatch e1/body/arg[1]
(def e1 (+ 1 true))
;!! type.not_a_function e2/body/arg[0]
(def e2 (1 2))
;!! resolve.unknown_var e3/body
(def e3 lenght)
;!! type.ctor_arity e4/body
(def e4 (Cons 1))
;!! type.infinite_type e5/body/fn-body/arg[0]
(def e5 (fn (x) (x x)))
;!! type.not_first_order e6/body/arg[0]
(def e6 (eq (fn (x) x) (fn (x) x)))
;!! type.non_exhaustive e7/body/fn-body
(def e7 (fn (xs) (match xs ((Nil) 0))))
;!! type.redundant_arm e8/body/fn-body/arm[1]
(def e8 (fn (xs) (match xs (_ 0) ((Nil) 1))))
;!! type.value_restriction e9
(def e9 (ref (Nil)))
;!! resolve.builtin_name +
(def + 1)
;!! type.mismatch e10/body/fn-body
(def e10 : (forall (a) (-> a Int)) (fn (x) x))
;!! type.unbound_type_var e11/body/fn-body/ann
(def e11 (fn (x) (the b x)))
(def fine (fn (x) (e1 x)))
