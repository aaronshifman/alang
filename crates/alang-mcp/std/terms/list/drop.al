(namespace list)
(def drop : (forall (a) (-> Int (List a) (! [] (List a))))
  (fn (n xs)
    (if (<= n 0) xs (match xs ((Nil) (Nil)) ((Cons _ r) (drop (- n 1) r))))))
