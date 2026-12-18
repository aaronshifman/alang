(namespace hashtrie)
(def ht-to-sorted-list : (forall (k v)
                           (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (fn (t) (sort-by key-of (ht-to-list t))))
