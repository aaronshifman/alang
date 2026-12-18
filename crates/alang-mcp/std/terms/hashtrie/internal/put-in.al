(namespace hashtrie.internal)
(def put-in : (forall (k v)
                (-> (-> k (! [] Bool))
                  Int
                  k
                  v
                  (List Int)
                  Int
                  (List (Pair Int (TrieNode k v)))
                  (! [] (Pair (List (Pair Int (TrieNode k v))) Bool))))
  (fn (hit h x y ms c cs)
    (match cs
      ((Nil) (Pair (Cons (Pair c (TrieLeaf h x y)) cs) true))
      ((Cons p r)
        (match p
          ((Pair j n)
            (if (< c j)
              (Pair (Cons (Pair c (TrieLeaf h x y)) cs) true)
              (if (< j c)
                (match (put-in hit h x y ms c r)
                  ((Pair r2 new) (Pair (Cons p r2) new)))
                (match (put hit h x y ms n)
                  ((Pair n2 new) (Pair (Cons (set-child p n2) r) new)))))))))))
