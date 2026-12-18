(namespace list.internal)
(def group-go : (forall (a k e)
                  (-> (-> a (! e k))
                    k
                    (List a)
                    (List (Pair k (List a)))
                    (List a)
                    (! e (List (Pair k (List a))))))
  (fn (key k cur done xs)
    (match xs
      ((Nil) (reverse (Cons (Pair k (reverse cur)) done)))
      ((Cons y r)
        (let ((ky (key y)))
          (if (eq ky k)
            (group-go key k (Cons y cur) done r)
            (group-go key
              ky
              (Cons y (Nil))
              (Cons (Pair k (reverse cur)) done)
              r)))))))
