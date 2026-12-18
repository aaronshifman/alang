(namespace random.internal)
(def next : (-> Gen (! [exn] (Pair Int Gen)))
  (fn (g)
    (match g
      ((GenState s) (let ((t (+ s gamma))) (Pair (mix t) (GenState t)))))))
