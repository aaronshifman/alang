(namespace map)
(spec map-remove : (forall (k v) (-> (Map k v) k (! [] (Map k v)))) (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs)))) (agrees (map-remove (map-from-list kvs) k) (alist-remove (alist-from-list kvs) k))))))
