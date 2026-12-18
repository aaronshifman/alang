(namespace task)
(law with-timeout-falls-back
  (fn (ms d x y)
    (let ((t (+ 1 (abs (% ms 50)))))
      (eq
        (timed
          (fn ()
            (with-timeout t y (fn () (after (+ t (+ 1 (abs (% d 10)))) x)))))
        (Pair t y)))))
