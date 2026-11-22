; Mutually recursive definitions share one type variable, so first-order reaches both.
;!! type.not_first_order bad/body/fn-body/head
(def same : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))
(def f (fn (x) (g x)))
(def g (fn (y) (if (same y y) y (f y))))
(def bad (fn (u) (f (fn (z) (+ z 1)))))
