(namespace map)
(spec map-keys : (forall (k v) (-> (Map k v) (! [] (List k))))
  (prop model
    (fn (kvs)
      (eq (map-keys (map-from-list kvs))
        (map (fn (p) (match p ((Pair k _) k))) (alist-from-list kvs))))))
