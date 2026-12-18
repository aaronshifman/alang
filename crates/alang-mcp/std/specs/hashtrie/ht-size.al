(namespace hashtrie)
(spec ht-size : (forall (k v) (-> (HashTrie k v) (! [] Int)))
  (prop model
    (fn (kvs) (eq (ht-size (ht-from-list kvs)) (length (model kvs))))))
