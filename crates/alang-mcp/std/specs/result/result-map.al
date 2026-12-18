(namespace result)
(spec result-map : (forall (a b x e)
                     (-> (-> a (! e b)) (Result a x) (! e (Result b x))))
  (prop err
    (fn (x)
      (eq (result-map (fn (y) (- y 1)) (the (Result Int Int) (Err x)))
        (Err x))))
  (prop identity (fn (r) (eq (result-map (fn (y) y) r) r)))
  (prop ok
    (fn (v)
      (eq (result-map (fn (y) (- y 1)) (the (Result Int Int) (Ok v)))
        (Ok (- v 1))))))
