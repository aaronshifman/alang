(namespace hashtrie.internal)
(def bucket-remove : (forall (k v) (-> (-> k (! [] Bool)) (List (Pair k v)) (! [] (Option (List (Pair k v)))))) (fn (hit kvs) (match kvs ((Nil) (None)) ((Cons p r) (match p ((Pair k2 _) (if (hit k2) (Some r) (match (bucket-remove hit r) ((None) (None)) ((Some r2) (Some (Cons p r2)))))))))))
