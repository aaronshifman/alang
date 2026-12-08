(namespace hashtrie)
(def ht-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashTrie k v) (! e b))) (fn (f acc t) (fold (fn (b p) (match p ((Pair k v) (f b k v)))) acc (ht-to-list t))))
