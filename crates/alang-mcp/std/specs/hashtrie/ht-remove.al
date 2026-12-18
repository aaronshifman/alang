(namespace hashtrie)
(spec ht-remove : (forall (k v) (-> k (HashTrie k v) (! [] (HashTrie k v))))
  (prop model
    (fn (kvs k)
      (let ((kvs (small kvs)) (k (% k 5)))
        (eq (ht-to-sorted-list (ht-remove k (ht-from-list kvs)))
          (map-to-list (map-remove k (map-from-list kvs)))))))
  (prop persistent
    (fn (kvs k)
      (let ((t (ht-from-list (small kvs))))
        (if (eq (ht-get (% k 5) (ht-remove (% k 5) t)) (None))
          (eq (ht-to-sorted-list t) (model (small kvs)))
          false))))
  (prop to-empty
    (fn (kvs)
      (eq
        (root (fold (fn (t p) (ht-remove (key-of p) t)) (ht-from-list kvs) kvs))
        (None)))))
