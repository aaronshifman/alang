(namespace hashmap)
(spec hm-to-list : (forall (k v)
                     (-> (HashMap k v) (! [st exn div] (List (Pair k v)))))
  (prop model
    (fn (kvs) (eq (sort (hm-to-list (hm-from-list kvs))) (model kvs)))))
