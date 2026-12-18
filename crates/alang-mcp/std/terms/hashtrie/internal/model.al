(namespace hashtrie.internal)
(def model : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (fn (kvs) (map-to-list (map-from-list kvs))))
