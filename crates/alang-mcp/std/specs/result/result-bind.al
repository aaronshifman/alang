(namespace result)
(spec result-bind : (forall (a b x e)
                      (-> (-> a (! e (Result b x)))
                        (Result a x)
                        (! e (Result b x))))
  (prop err
    (fn (x)
      (eq (result-bind (fn (y) (Ok y)) (the (Result Int Int) (Err x)))
        (Err x))))
  (prop identity (fn (r) (eq (result-bind (fn (y) (Ok y)) r) r)))
  (prop ok
    (fn (v)
      (eq (result-bind (fn (y) (if (> y 0) (Ok (- y 1)) (Err y))) (Ok v))
        (if (> v 0) (Ok (- v 1)) (Err v))))))
