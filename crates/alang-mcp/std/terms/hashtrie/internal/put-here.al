(namespace hashtrie.internal)
(def put-here : (forall (k v)
                  (-> (-> k (! [] Bool))
                    Int
                    k
                    v
                    (List Int)
                    (TrieNode k v)
                    Int
                    (List (Pair k v))
                    (! [] (Pair (TrieNode k v) Bool))))
  (fn (hit h x y ms node h2 kvs)
    (if (eq h h2)
      (match (bucket-put hit x y kvs)
        ((Pair kvs2 new) (Pair (bucket-of h2 kvs2) new)))
      (Pair (pair-node ms node h2 (TrieLeaf h x y) h) true))))
