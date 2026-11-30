(namespace string.internal)
(def pairs : (-> (List String) (! [] (List String))) (fn (xs) (match xs ((Nil) (Nil)) ((Cons a r) (match r ((Nil) xs) ((Cons b rest) (Cons (string-append a b) (pairs rest))))))))
