(namespace list)
(def group-by : (forall (a k e)
                  (-> (-> a (! e k)) (List a) (! e (List (Pair k (List a))))))
  (fn (key xs)
    (match xs
      ((Nil) (Nil))
      ((Cons x r)
        (let ((k (key x))) (group-go key k (Cons x (Nil)) (Nil) r))))))
