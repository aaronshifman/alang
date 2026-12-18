(namespace float)
(def float-min : (-> Float Float (! [] Float))
  (fn (x y)
    (if (is-nan x)
      x
      (if (is-nan y) y (if (<. x y) x (if (<. y x) y (if (eq x -0.0) x y)))))))
