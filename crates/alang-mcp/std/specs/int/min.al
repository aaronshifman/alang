(namespace int)
(spec min : (-> Int Int (! [] Int))
  (prop below-both
    (fn (a b) (let ((m (min a b))) (if (<= m a) (<= m b) false))))
  (prop example (fn () (if (eq (min 3 -2) -2) (eq (min -2 3) -2) false)))
  (prop one-of (fn (a b) (let ((m (min a b))) (if (eq m a) true (eq m b))))))
