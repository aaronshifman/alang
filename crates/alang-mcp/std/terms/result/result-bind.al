(namespace result)
(def result-bind : (forall (a b x e) (-> (-> a (! e (Result b x))) (Result a x) (! e (Result b x)))) (fn (f r) (match r ((Ok v) (f v)) ((Err x) (Err x)))))
