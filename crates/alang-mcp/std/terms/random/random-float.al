(namespace random)
(def random-float : (-> Gen (! [exn] (Pair Float Gen)))
  (fn (g)
    (match (next g)
      ((Pair v g2)
        (Pair
          (*. (int->float (shift-right-logical 10 v)) 1.1102230246251565e-16)
          g2)))))
