(namespace float)
(spec float-sign : (-> Float (! [] Float))
  (prop cases
    (fn (x)
      (if (is-nan x)
        (is-nan (float-sign x))
        (let ((s (float-sign x)))
          (if (<. 0.0 x) (eq s 1.0) (if (<. x 0.0) (eq s -1.0) (eq s x)))))))
  (prop magnitude
    (fn (x)
      (if (if (is-nan x) true (is-infinite x))
        true
        (same (*. (float-sign x) (float-abs x)) x)))))
