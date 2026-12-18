(namespace hashtrie)
(spec ht-to-sorted-list : (forall (k v)
                            (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (prop model
    (fn (kvs) (eq (ht-to-sorted-list (ht-from-list kvs)) (model kvs)))))
