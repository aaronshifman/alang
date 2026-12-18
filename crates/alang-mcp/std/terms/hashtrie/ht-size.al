(namespace hashtrie)
(def ht-size : (forall (k v) (-> (HashTrie k v) (! [] Int)))
  (fn (t) (match t ((TrieOf n _) n))))
