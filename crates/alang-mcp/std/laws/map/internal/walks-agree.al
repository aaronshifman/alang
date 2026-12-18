(namespace map.internal)
(law walks-agree
  (fn (kvs)
    (let ((m (map-from-list kvs)) (xs (alist-from-list kvs)))
      (if (eq (map-keys m) (map (fn (p) (match p ((Pair k _) k))) xs))
        (eq (map-values m) (map (fn (p) (match p ((Pair _ v) v))) xs))
        false))))
