(namespace random)
(def random-bool : (-> Gen (! [exn] (Pair Bool Gen)))
  (fn (g) (match (next g) ((Pair v g2) (Pair (< v 0) g2)))))
