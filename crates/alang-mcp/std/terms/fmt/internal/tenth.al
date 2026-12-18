(namespace fmt.internal)
(def tenth : (-> Int (! [] Float))
  (fn (f) (fold (fn (acc _) (/. acc 10.0)) 1.0 (range 0 f))))
