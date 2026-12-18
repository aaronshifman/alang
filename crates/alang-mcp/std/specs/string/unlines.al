(namespace string)
(spec unlines : (-> (List String) (! [] String))
  (prop cons
    (fn (x xs)
      (eq (unlines (Cons x xs))
        (string-append x (string-append "\n" (unlines xs))))))
  (prop example
    (fn () (eq (unlines (Cons "a" (Cons "" (Cons "b" (Nil))))) "a\n\nb\n")))
  (prop nil (fn () (eq (unlines (Nil)) ""))))
