(namespace map)
(spec map-put : (forall (k v) (-> (Map k v) k v (! [] (Map k v)))) (prop model (fn (kvs k v) (agrees (map-put (map-from-list kvs) k v) (alist-put (alist-from-list kvs) k v)))))
