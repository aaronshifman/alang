(namespace int)
(spec abs : (-> Int (! [] Int))
  (prop examples
    (fn () (if (eq (abs -3) 3) (if (eq (abs 4) 4) (eq (abs 0) 0) false) false)))
  (prop int-min (fn () (eq (abs -4611686018427387904) -4611686018427387904)))
  (prop negation (fn (x) (eq (abs (- 0 x)) (abs x))))
  (prop non-negative
    (fn (x) (if (eq x -4611686018427387904) true (>= (abs x) 0))))
  (prop one-of (fn (x) (let ((y (abs x))) (if (eq y x) true (eq y (- 0 x)))))))
