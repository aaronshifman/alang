(namespace float)
(def float-abs : (-> Float (! [] Float)) (fn (x) (if (<=. x 0.0) (-. 0.0 x) x)))
