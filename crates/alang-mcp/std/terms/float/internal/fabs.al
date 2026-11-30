(namespace float.internal)
(def fabs : (-> Float (! [] Float)) (fn (x) (if (<=. x 0.0) (-. 0.0 x) x)))
