(namespace hashmap)
(def hm-to-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v))))) (fn (m) (match (table m) ((TableOf _ _ _ a) (let ((n (array-length a))) (fold (fn (acc i) (match (array-get (- (- n 1) i) a) ((SlotFull _ k v) (Cons (Pair k v) acc)) (_ acc))) (Nil) (range 0 n)))))))
