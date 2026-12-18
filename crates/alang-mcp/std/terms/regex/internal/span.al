(namespace regex.internal)
(def span : (-> (Option Match) (! [] (Option (Pair Int Int))))
  (fn (m) (option-map (fn (x) (Pair (match-start x) (match-end x))) m)))
