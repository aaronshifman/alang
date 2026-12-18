(namespace hashtrie.internal)
(def put : (forall (k v)
             (-> (-> k (! [] Bool))
               Int
               k
               v
               (List Int)
               (TrieNode k v)
               (! [] (Pair (TrieNode k v) Bool))))
  (fn (hit h x y ms node)
    (match node
      ((TrieLeaf h2 k2 y2)
        (put-here hit h x y ms node h2 (Cons (Pair k2 y2) (Nil))))
      ((TrieBucket h2 kvs) (put-here hit h x y ms node h2 kvs))
      ((TrieBranch cs)
        (match (put-in hit h x y (drop 1 ms) (chunk h ms) cs)
          ((Pair cs2 new) (Pair (TrieBranch cs2) new)))))))
