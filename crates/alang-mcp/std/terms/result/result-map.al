(namespace result)
(def result-map : (forall (a b x e)
                    (-> (-> a (! e b)) (Result a x) (! e (Result b x))))
  (fn (f r) (match r ((Ok v) (Ok (f v))) ((Err x) (Err x)))))
