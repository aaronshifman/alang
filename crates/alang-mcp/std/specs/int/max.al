(namespace int)
(spec max : (-> Int Int (! [] Int))
  (prop above-both
    (fn (a b) (let ((m (max a b))) (if (>= m a) (>= m b) false))))
  (prop example (fn () (if (eq (max 3 -2) 3) (eq (max -2 3) 3) false)))
  (prop one-of (fn (a b) (let ((m (max a b))) (if (eq m a) true (eq m b))))))
