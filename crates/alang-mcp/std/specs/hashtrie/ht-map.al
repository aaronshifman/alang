(namespace hashtrie)
(spec ht-map : (forall (k v w e)
                 (-> (-> v (! e w)) (HashTrie k v) (! e (HashTrie k w))))
  (prop model
    (fn (kvs)
      (eq (ht-to-sorted-list (ht-map (fn (v) (- v 1)) (ht-from-list kvs)))
        (map (fn (p) (match p ((Pair k v) (Pair k (- v 1))))) (model kvs))))))
