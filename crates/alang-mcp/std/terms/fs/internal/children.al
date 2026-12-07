(namespace fs.internal)
(def children (fn (d fs) (dedup (sort (concat-map (fn (k) (match (below d k) ((Some r) (Cons (first-seg r) (Nil))) ((None) (Nil)))) (map-keys fs))))))
