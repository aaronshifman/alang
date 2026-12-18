(namespace random.internal)
(def ints : (-> Gen Int (! [exn] (List Int)))
  (fn (g k)
    (draws (fn (h) (random-int -4611686018427387904 4611686018427387903 h))
      g
      k)))
