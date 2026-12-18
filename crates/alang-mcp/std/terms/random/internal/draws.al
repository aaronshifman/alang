(namespace random.internal)
(def draws : (forall (a)
               (-> (-> Gen (! [exn] (Pair a Gen))) Gen Int (! [exn] (List a))))
  (fn (draw g k)
    (match (fold
             (fn (acc _)
               (match acc
                 ((Pair out h)
                   (match (draw h) ((Pair v h2) (Pair (Cons v out) h2))))))
             (Pair (Nil) g)
             (range 0 k))
      ((Pair out _) (reverse out)))))
