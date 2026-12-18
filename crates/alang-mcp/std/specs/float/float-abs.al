(namespace float)
(spec float-abs : (-> Float (! [] Float))
  (prop examples
    (fn ()
      (if (eq (float-abs -2.5) 2.5)
        (if (eq (float-abs 3.0) 3.0)
          (if (eq (float-abs -0.0) 0.0)
            (if (eq (float-abs 0.0) 0.0) (eq (float-abs #-inf) #inf) false)
            false)
          false)
        false)))
  (prop non-negative
    (fn (x) (if (is-nan x) (is-nan (float-abs x)) (<=. 0.0 (float-abs x)))))
  (prop one-of
    (fn (x) (let ((a (float-abs x))) (if (eq a x) true (eq a (-. 0.0 x)))))))
