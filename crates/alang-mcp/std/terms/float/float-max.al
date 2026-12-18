(namespace float)
(def float-max : (-> Float Float (! [] Float))
  (fn (x y)
    (if (is-nan x)
      x
      (if (is-nan y) y (if (<. x y) y (if (<. y x) x (if (eq x 0.0) x y)))))))
