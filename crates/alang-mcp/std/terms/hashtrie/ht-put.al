(namespace hashtrie)
(def ht-put : (forall (k v) (-> k v (HashTrie k v) (! [] (HashTrie k v))))
  (fn (k v t) (trie-put keys k v t)))
