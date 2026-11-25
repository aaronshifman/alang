(namespace result)
(def result-map (fn (f r) (match r ((Ok v) (Ok (f v))) ((Err x) (Err x)))))
