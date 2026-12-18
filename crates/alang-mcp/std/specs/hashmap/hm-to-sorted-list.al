(namespace hashmap)
(spec hm-to-sorted-list : (forall (k v)
                            (-> (HashMap k v)
                              (! [st exn div] (List (Pair k v)))))
  (prop model
    (fn (kvs) (eq (hm-to-sorted-list (hm-from-list kvs)) (model kvs)))))
