(namespace hashtrie)
(def ht-remove : (forall (k v) (-> k (HashTrie k v) (! [] (HashTrie k v))))
  (fn (k t) (trie-remove keys k t)))
