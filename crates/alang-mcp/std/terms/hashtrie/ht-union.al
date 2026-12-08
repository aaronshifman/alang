(namespace hashtrie)
(def ht-union : (forall (k v) (-> (HashTrie k v) (HashTrie k v) (! [] (HashTrie k v)))) (fn (a b) (fold (fn (t p) (match p ((Pair k v) (ht-put k v t)))) a (ht-to-list b))))
