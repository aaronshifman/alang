(namespace queue)
(def peek-front : (forall (a) (-> (Queue a) (! [] (Option a)))) (fn (q) (match (pop-front q) ((None) (None)) ((Some (Pair x _)) (Some x)))))
