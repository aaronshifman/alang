(namespace result)
(def result-map-err : (forall (a x y e)
                        (-> (-> x (! e y)) (Result a x) (! e (Result a y))))
  (fn (f r) (match r ((Ok v) (Ok v)) ((Err x) (Err (f x))))))
