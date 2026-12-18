(namespace hashtrie.internal)
(def get-in : (forall (k v)
                (-> (-> k (! [] Bool))
                  Int
                  (List Int)
                  Int
                  (List (Pair Int (TrieNode k v)))
                  (! [] (Option v))))
  (fn (hit h ms c cs)
    (match cs
      ((Nil) (None))
      ((Cons (Pair j n) r)
        (if (eq j c) (get hit h ms n) (get-in hit h ms c r))))))
