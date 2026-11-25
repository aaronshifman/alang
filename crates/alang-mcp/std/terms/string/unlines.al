(namespace string)
(def unlines (fn (xs) (match xs ((Nil) "") ((Cons x r) (string-append x (string-append "\n" (unlines r)))))))
