(namespace regex.internal)
(def normalize : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (fn (rs) (merge-ranges (sort rs))))
