(namespace list.internal)
(def enumerate-from : (forall (a) (-> Int (List a) (! [] (List (Pair Int a)))))
  (fn (i xs)
    (match xs
      ((Nil) (Nil))
      ((Cons x r) (Cons (Pair i x) (enumerate-from (+ i 1) r))))))
