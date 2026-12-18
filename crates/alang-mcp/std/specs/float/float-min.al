(namespace float)
(spec float-min : (-> Float Float (! [] Float))
  (prop an-argument
    (fn (x y) (let ((m (float-min x y))) (if (eq m x) true (eq m y)))))
  (prop below-both
    (fn (x y)
      (if (if (is-nan x) true (is-nan y))
        true
        (let ((m (float-min x y))) (if (<=. m x) (<=. m y) false)))))
  (prop commutes (fn (x y) (eq (float-min x y) (float-min y x))))
  (prop nan-and-zero
    (fn ()
      (if (is-nan (float-min -0.0 #nan)) (is-nan (float-min #nan -0.0)) false)))
  (prop nan-left (fn (y) (is-nan (float-min #nan y))))
  (prop nan-right (fn (x) (is-nan (float-min x #nan))))
  (prop signed-zero
    (fn ()
      (if (eq (float-min 0.0 -0.0) -0.0)
        (eq (float-min -0.0 0.0) -0.0)
        false))))
