(namespace hashmap)
(def hm-new : (forall (k v) (-> Unit (! [st exn] (HashMap k v))))
  (fn () (new-with keys)))
