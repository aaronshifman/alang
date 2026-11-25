(namespace string)
(spec join : (-> (List String) String (! [] String)) (prop cons (fn (p q ps sep) (eq (join (Cons p (Cons q ps)) sep) (string-append p (string-append sep (join (Cons q ps) sep)))))) (prop example (fn () (eq (join (Cons "a" (Cons "" (Cons "b" (Nil)))) ", ") "a, , b"))) (prop nil (fn (sep) (eq (join (Nil) sep) ""))) (prop one (fn (p sep) (eq (join (Cons p (Nil)) sep) p))))
