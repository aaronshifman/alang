(namespace map)
(spec map-values : (forall (k v) (-> (Map k v) (! [] (List v))))
  (prop model
    (fn (kvs)
      (eq (map-values (map-from-list kvs))
        (map (fn (p) (match p ((Pair _ v) v))) (alist-from-list kvs))))))
