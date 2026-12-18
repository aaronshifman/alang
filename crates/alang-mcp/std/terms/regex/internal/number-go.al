(namespace regex.internal)
(def number-go : (-> (List (Pair Int Int))
                   Int
                   (! [] (Pair Int (List (Pair Int Int)))))
  (fn (cs v)
    (match cs
      ((Cons (Pair _ c) r)
        (if (digit? c)
          (number-go r (if (< v 100000) (+ (* v 10) (- c 48)) 1000001))
          (Pair v cs)))
      ((Nil) (Pair v cs)))))
