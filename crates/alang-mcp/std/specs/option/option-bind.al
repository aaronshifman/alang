(namespace option)
(spec option-bind : (forall (a b e)
                      (-> (-> a (! e (Option b))) (Option a) (! e (Option b))))
  (prop identity (fn (o) (eq (option-bind (fn (y) (Some y)) o) o)))
  (prop none (fn () (eq (option-bind (fn (x) (Some x)) (None)) (None))))
  (prop some
    (fn (x)
      (eq (option-bind (fn (y) (if (> y 0) (Some (- y 1)) (None))) (Some x))
        (if (> x 0) (Some (- x 1)) (None))))))
