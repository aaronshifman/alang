(namespace option)
(spec option-map : (forall (a b e)
                     (-> (-> a (! e b)) (Option a) (! e (Option b))))
  (prop composes
    (fn (o)
      (eq (option-map (fn (y) (* y 2)) (option-map (fn (y) (+ y 1)) o))
        (option-map (fn (y) (* (+ y 1) 2)) o))))
  (prop identity (fn (o) (eq (option-map (fn (y) y) o) o)))
  (prop none (fn () (eq (option-map (fn (x) (+ x 1)) (None)) (None))))
  (prop some
    (fn (x) (eq (option-map (fn (y) (- y 1)) (Some x)) (Some (- x 1))))))
