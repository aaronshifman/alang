(namespace float)
(spec float-max : (-> Float Float (! [] Float))
  (prop above-both
    (fn (x y)
      (if (if (is-nan x) true (is-nan y))
        true
        (let ((m (float-max x y))) (if (<=. x m) (<=. y m) false)))))
  (prop an-argument
    (fn (x y) (let ((m (float-max x y))) (if (eq m x) true (eq m y)))))
  (prop commutes (fn (x y) (eq (float-max x y) (float-max y x))))
  (prop nan-and-zero
    (fn ()
      (if (is-nan (float-max 0.0 #nan)) (is-nan (float-max #nan 0.0)) false)))
  (prop nan-left (fn (y) (is-nan (float-max #nan y))))
  (prop nan-right (fn (x) (is-nan (float-max x #nan))))
  (prop signed-zero
    (fn ()
      (if (eq (float-max 0.0 -0.0) 0.0) (eq (float-max -0.0 0.0) 0.0) false))))
