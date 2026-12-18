(namespace hashtrie)
(def ht-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (HashTrie k v))))
  (fn (kvs)
    (fold (fn (t p) (match p ((Pair k v) (ht-put k v t)))) ht-empty kvs)))
