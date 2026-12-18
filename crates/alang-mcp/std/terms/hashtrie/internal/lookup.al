(namespace hashtrie.internal)
(def lookup : (forall (k v)
                (-> (-> k (! [] Bool)) (List (Pair k v)) (! [] (Option v))))
  (fn (hit kvs)
    (match kvs
      ((Nil) (None))
      ((Cons (Pair k2 y) r) (if (hit k2) (Some y) (lookup hit r))))))
