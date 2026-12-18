(namespace hashtrie)
(spec ht-get : (forall (k v) (-> k (HashTrie k v) (! [] (Option v))))
  (prop present
    (fn (as k v bs)
      (let ((kvs (append as (Cons (Pair k v) bs))))
        (eq (ht-get k (ht-from-list kvs)) (map-get k (map-from-list kvs))))))
  (prop small
    (fn (kvs k)
      (let ((kvs (small kvs)) (k (% k 5)))
        (eq (ht-get k (ht-from-list kvs)) (map-get k (map-from-list kvs)))))))
