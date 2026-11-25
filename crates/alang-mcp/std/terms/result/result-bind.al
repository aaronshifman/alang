(namespace result)
(def result-bind (fn (f r) (match r ((Ok v) (f v)) ((Err x) (Err x)))))
