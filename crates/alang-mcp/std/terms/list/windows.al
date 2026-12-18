(namespace list)
(def windows : (forall (a) (-> Int (List a) (! [] (List (List a)))))
  (fn (n xs) (if (< n 1) (Nil) (windows-go n (length xs) xs))))
