(namespace string)
(spec join : (-> String (List String) (! [] String))
  (prop cons
    (fn (p q ps sep)
      (eq (join sep (Cons p (Cons q ps)))
        (string-append p (string-append sep (join sep (Cons q ps)))))))
  (prop example
    (fn () (eq (join ", " (Cons "a" (Cons "" (Cons "b" (Nil))))) "a, , b")))
  (prop nil (fn (sep) (eq (join sep (Nil)) "")))
  (prop one (fn (p sep) (eq (join sep (Cons p (Nil))) p))))
