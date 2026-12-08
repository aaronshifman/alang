(namespace hashmap)
(def hm-update : (forall (k v e) (-> (-> (Option v) (! e (Option v))) k (HashMap k v) (! [st exn div | e] Unit))) (fn (f k m) (match (f (hm-get k m)) ((None) (hm-remove k m)) ((Some v) (hm-put k v m)))))
