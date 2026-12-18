(namespace random)
(def random-shuffle : (forall (a)
                        (-> (List a) Gen (! [exn] (Pair (List a) Gen))))
  (fn (xs g)
    (match (fold
             (fn (acc x)
               (match acc
                 ((Pair ks h)
                   (match (next h)
                     ((Pair k h2) (Pair (Cons (Pair k x) ks) h2))))))
             (Pair (Nil) g)
             xs)
      ((Pair ks g2)
        (Pair
          (map (fn (p) (match p ((Pair _ x) x)))
            (sort-by (fn (p) (match p ((Pair k _) k))) ks))
          g2)))))
