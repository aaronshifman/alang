(namespace heap.internal)
(def pairs : (forall (a)
               (-> (-> a (! [] (-> a (! [] Int))))
                 (List (HeapTree a))
                 (! [] (List (HeapTree a)))))
  (fn (cmp ts)
    (match ts
      ((Nil) ts)
      ((Cons a r)
        (match r
          ((Nil) ts)
          ((Cons b rest) (Cons (merge cmp a b) (pairs cmp rest))))))))
