(namespace random.internal)
(def limit : (-> Int (! [exn] Int))
  (fn (n) (- int-max (% (+ (% int-max n) 1) n))))
