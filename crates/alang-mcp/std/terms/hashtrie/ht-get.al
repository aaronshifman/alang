(namespace hashtrie)
(def ht-get : (forall (k v) (-> k (HashTrie k v) (! [] (Option v))))
  (fn (k t) (trie-get keys k t)))
