(namespace map)
(spec map-remove : (forall (k v) (-> k (Map k v) (! [] (Map k v))))
  (prop present
    (fn (as k v bs)
      (let ((kvs (append as (Cons (Pair k v) bs))))
        (agrees (map-remove k (map-from-list kvs))
          (alist-remove (alist-from-list kvs) k))))))
