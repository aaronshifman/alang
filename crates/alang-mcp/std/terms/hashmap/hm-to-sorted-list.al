(namespace hashmap)
(def hm-to-sorted-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v))))) (fn (m) (sort-by (fn (p) (match p ((Pair k _) k))) (hm-to-list m))))
