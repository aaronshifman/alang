(namespace result)
(def result-map-err (fn (f r) (match r ((Ok v) (Ok v)) ((Err x) (Err (f x))))))
