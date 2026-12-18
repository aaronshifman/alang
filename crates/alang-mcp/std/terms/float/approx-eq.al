(namespace float)
(def approx-eq : (-> Float Float Float Float (! [] Bool))
  (fn (rel abs x y)
    (if (if (<=. x y) (<=. y x) false)
      true
      (if (if (is-finite x) (is-finite y) false)
        (let ((d (float-abs (-. x y))))
          (if (<=. d abs)
            true
            (<=. d (*. rel (float-max (float-abs x) (float-abs y))))))
        false))))
