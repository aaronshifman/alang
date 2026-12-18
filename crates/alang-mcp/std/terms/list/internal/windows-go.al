(namespace list.internal)
(def windows-go : (forall (a) (-> Int Int (List a) (! [] (List (List a)))))
  (fn (n len xs)
    (if (< len n)
      (Nil)
      (match xs
        ((Nil) (Nil))
        ((Cons _ r) (Cons (take n xs) (windows-go n (- len 1) r)))))))
