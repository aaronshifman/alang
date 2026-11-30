(namespace queue)
(def peek-back : (forall (a) (-> (Queue a) (! [] (Option a)))) (fn (q) (match (pop-back q) ((None) (None)) ((Some (Pair x _)) (Some x)))))
