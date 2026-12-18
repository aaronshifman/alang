(namespace hashtrie.internal)
(def bucket-put : (forall (k v)
                    (-> (-> k (! [] Bool))
                      k
                      v
                      (List (Pair k v))
                      (! [] (Pair (List (Pair k v)) Bool))))
  (fn (hit x y kvs)
    (match kvs
      ((Nil) (Pair (Cons (Pair x y) kvs) true))
      ((Cons (Pair k2 y2) r)
        (if (hit k2)
          (Pair (Cons (Pair k2 y) r) false)
          (match (bucket-put hit x y r)
            ((Pair r2 new) (Pair (Cons (Pair k2 y2) r2) new))))))))
