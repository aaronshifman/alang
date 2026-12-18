(namespace hashtrie.internal)
(def map-in : (forall (k v w e)
                (-> (-> v (! e w))
                  (List (Pair Int (TrieNode k v)))
                  (! e (List (Pair Int (TrieNode k w))))))
  (fn (f cs)
    (match cs
      ((Nil) (Nil))
      ((Cons (Pair c n) r) (Cons (Pair c (map-node f n)) (map-in f r))))))
