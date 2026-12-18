(namespace float)
(def float-sign : (-> Float (! [] Float))
  (fn (x) (if (<. 0.0 x) 1.0 (if (<. x 0.0) -1.0 x))))
