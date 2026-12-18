(namespace queue.internal)
(def drain-front : (forall (a) (-> (Queue a) (! [] (List a))))
  (fn (q)
    (match (fold
             (fn (acc _)
               (match acc
                 ((Pair out p)
                   (match (pop-front p)
                     ((None) acc)
                     ((Some (Pair x p2)) (Pair (Cons x out) p2))))))
             (Pair (Nil) q)
             (range 0 (queue-size q)))
      ((Pair out _) (reverse out)))))
