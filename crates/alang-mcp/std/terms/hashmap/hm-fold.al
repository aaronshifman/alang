(namespace hashmap)
(def hm-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashMap k v) (! [st exn div | e] b))) (fn (f acc m) (fold (fn (b p) (match p ((Pair k v) (f b k v)))) acc (hm-to-list m))))
