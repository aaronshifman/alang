(namespace hashtrie)
(spec ht-put : (forall (k v) (-> k v (HashTrie k v) (! [] (HashTrie k v))))
  (prop model
    (fn (kvs k v)
      (eq (ht-to-sorted-list (ht-put k v (ht-from-list kvs)))
        (map-to-list (map-put k v (map-from-list kvs))))))
  (prop persistent
    (fn (kvs k v)
      (let ((t (ht-from-list kvs)))
        (if (eq (ht-get k (ht-put k v t)) (Some v))
          (eq (ht-to-sorted-list t) (model kvs))
          false)))))
