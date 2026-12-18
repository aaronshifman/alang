(namespace queue.internal)
(def halves : (forall (a)
                (-> Int
                  Int
                  (List a)
                  (List a)
                  (! [] (Pair Int (Pair (List a) (List a))))))
  (fn (n k xs acc)
    (if (< (+ k k) n)
      (match xs
        ((Nil) (Pair k (Pair acc xs)))
        ((Cons x r) (halves n (+ k 1) r (Cons x acc))))
      (Pair k (Pair acc xs)))))
