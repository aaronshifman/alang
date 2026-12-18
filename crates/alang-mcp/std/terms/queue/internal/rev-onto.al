(namespace queue.internal)
(def rev-onto : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (rev-onto r (Cons x ys))))))
