(namespace result)
(spec result-map-err : (forall (a x y e)
                         (-> (-> x (! e y)) (Result a x) (! e (Result a y))))
  (prop err
    (fn (x)
      (eq (result-map-err (fn (y) (- y 1)) (the (Result Int Int) (Err x)))
        (Err (- x 1)))))
  (prop identity (fn (r) (eq (result-map-err (fn (y) y) r) r)))
  (prop ok
    (fn (v)
      (eq (result-map-err (fn (y) (- y 1)) (the (Result Int Int) (Ok v)))
        (Ok v)))))
