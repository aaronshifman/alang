(namespace hashtrie.internal)
(def small : (-> (List (Pair Int Int)) (! [exn] (List (Pair Int Int))))
  (fn (kvs) (map (fn (p) (match p ((Pair k v) (Pair (% k 5) v)))) kvs)))
