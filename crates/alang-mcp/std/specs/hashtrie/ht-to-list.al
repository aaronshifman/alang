(namespace hashtrie)
(spec ht-to-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (prop model
    (fn (kvs) (eq (sort (ht-to-list (ht-from-list kvs))) (model kvs))))
  (prop trie-order
    (fn (kvs) (in-trie-order keys (ht-to-list (ht-from-list kvs))))))
