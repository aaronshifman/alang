(namespace hashtrie)
(def ht-to-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (fn (t)
    (match t
      ((TrieOf _ root) (match root ((None) (Nil)) ((Some n) (walk n (Nil))))))))
