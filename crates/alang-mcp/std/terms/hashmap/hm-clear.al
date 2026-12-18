(namespace hashmap)
(def hm-clear : (forall (k v) (-> (HashMap k v) (! [st exn] Unit)))
  (fn (m) (match m ((HashMapOf _ r) (ref-set! (empty-table) r)))))
