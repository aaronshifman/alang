; A first-order violation discovered only after an annotated body is checked.
;!! type.not_first_order bad/body/head
(def same : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))
(def bad (same (fn (x) x) (fn (x) x)))
