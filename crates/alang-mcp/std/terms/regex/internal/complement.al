(namespace regex.internal)
(def complement : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (fn (rs) (complement-from 0 rs)))
