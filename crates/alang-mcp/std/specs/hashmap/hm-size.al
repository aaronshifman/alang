(namespace hashmap)
(spec hm-size : (forall (k v) (-> (HashMap k v) (! [st exn div] Int)))
  (prop model
    (fn (kvs) (eq (hm-size (hm-from-list kvs)) (length (model kvs))))))
