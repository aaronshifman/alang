; Mutual recursion, use before definition, and annotations.
;=> even? : (-> Int (! [div] Bool))
(def even? (fn (n) (if (eq n 0) true (odd? (- n 1)))))
;=> odd? : (-> Int (! [div] Bool))
(def odd? (fn (n) (if (eq n 0) false (even? (- n 1)))))
;=> early : Int
(def early (late 3))
;=> late : (forall (a) (-> a a))
(def late (fn (x) x))
;=> konst : (forall (a b) (-> a b a))
(def konst : (forall (a b) (-> a b a)) (fn (x _) (the a x)))
