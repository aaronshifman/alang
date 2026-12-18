(namespace random)
(law bools-are-even
  (fn (s)
    (let ((n
            (length
              (filter (fn (b) b)
                (draws random-bool (random-from-seed s) 1000)))))
      (if (<= 406 n) (<= n 594) false))))
