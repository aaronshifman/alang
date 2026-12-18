(namespace fmt.internal)
(def digits-int : (-> (List Int) (! [] Int))
  (fn (ds) (fold (fn (acc d) (+ (* acc 10) d)) 0 ds)))
