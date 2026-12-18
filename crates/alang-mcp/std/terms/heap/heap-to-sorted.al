(namespace heap)
(def heap-to-sorted : (forall (a) (-> (Heap a) (! [] (List a))))
  (fn (h)
    (match (fold
             (fn (acc _)
               (match acc
                 ((Pair out g)
                   (match (heap-pop-min g)
                     ((Some (Pair x g2)) (Pair (Cons x out) g2))
                     ((None) acc)))))
             (Pair (Nil) h)
             (range 0 (heap-size h)))
      ((Pair out _) (reverse out)))))
