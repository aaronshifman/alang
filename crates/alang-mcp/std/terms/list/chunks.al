(namespace list)
(def chunks : (forall (a) (-> Int (List a) (! [] (List (List a)))))
  (fn (n xs) (chunks-go (if (< n 1) 1 n) 0 (Nil) (Nil) xs)))
