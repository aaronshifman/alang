(namespace heap.internal)
(def merge-all : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (List (HeapTree a)) (! [div] (HeapTree a)))) (fn (cmp ts) (match ts ((Nil) (HeapLeaf)) ((Cons t r) (match r ((Nil) t) ((Cons _ _) (merge-all cmp (pairs cmp ts))))))))
