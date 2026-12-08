(namespace hashtrie.internal)
(def build : (forall (k v) (-> (hashtrie.Keys k) (List (Pair k v)) (! [] (HashTrie k v)))) (fn (ks kvs) (fold (fn (t p) (match p ((Pair x y) (trie-put ks x y t)))) ht-empty kvs)))
