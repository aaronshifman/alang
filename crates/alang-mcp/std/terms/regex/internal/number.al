(namespace regex.internal)
(def number : (-> (List (Pair Int Int))
                (! [] (Option (Pair Int (List (Pair Int Int))))))
  (fn (cs)
    (match cs
      ((Cons (Pair _ c) r) (if (digit? c) (Some (number-go r (- c 48))) (None)))
      ((Nil) (None)))))
