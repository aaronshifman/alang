(namespace hashtrie)
(def ht-has : (forall (k v) (-> k (HashTrie k v) (! [] Bool)))
  (fn (k t) (match (ht-get k t) ((Some _) true) ((None) false))))
