(namespace task)
(law with-timeout-waits-for-quick
  (fn (ms d x y)
    (let ((t (+ 1 (abs (% ms 50)))))
      (eq
        (timed
          (fn ()
            (with-timeout (+ t (+ 1 (abs (% d 10)))) y (fn () (after t x)))))
        (Pair t x)))))
