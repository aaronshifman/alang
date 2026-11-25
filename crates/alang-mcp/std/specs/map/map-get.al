(namespace map)
(spec map-get : (forall (k v) (-> (Map k v) k (! [] (Option v)))) (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs)))) (eq (map-get (map-from-list kvs) k) (alist-get (alist-from-list kvs) k))))) (prop small (fn (kvs k) (let ((kvs (small kvs)) (k (% k 5))) (eq (map-get (map-from-list kvs) k) (alist-get (alist-from-list kvs) k))))))
