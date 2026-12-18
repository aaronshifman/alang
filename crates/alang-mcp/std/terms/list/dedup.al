(namespace list)
(def dedup : (forall (a) (-> (List a) (! [] (List a))))
  (fn (xs) (map (fn (g) (match g ((Pair k _) k))) (group-by (fn (x) x) xs))))
