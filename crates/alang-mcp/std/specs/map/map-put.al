(namespace map)
(spec map-put : (forall (k v) (-> k v (Map k v) (! [] (Map k v))))
  (prop model
    (fn (kvs k v)
      (agrees (map-put k v (map-from-list kvs))
        (alist-put (alist-from-list kvs) k v)))))
