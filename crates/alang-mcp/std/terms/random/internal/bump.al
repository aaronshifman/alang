(namespace random.internal)
(def bump : (-> Tally Int Gen (! [] Tally))
  (fn (t x g)
    (match t
      ((Tally a b c d _)
        (if (< x 2)
          (if (eq x 0) (Tally (+ a 1) b c d g) (Tally a (+ b 1) c d g))
          (if (eq x 2) (Tally a b (+ c 1) d g) (Tally a b c (+ d 1) g)))))))
