(namespace queue.internal)
(def drain-back : (forall (a) (-> (Queue a) (! [] (List a))))
  (fn (q)
    (match (fold
             (fn (acc _)
               (match acc
                 ((Pair out p)
                   (match (pop-back p)
                     ((None) acc)
                     ((Some (Pair x p2)) (Pair (Cons x out) p2))))))
             (Pair (Nil) q)
             (range 0 (queue-size q)))
      ((Pair out _) (reverse out)))))
