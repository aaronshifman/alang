(namespace string)
(spec from-chars : (-> (List Char) (! [] String))
  (prop cons
    (fn (c cs)
      (eq (from-chars (Cons c cs))
        (string-append (char->string c) (from-chars cs)))))
  (prop example
    (fn ()
      (eq (from-chars (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil))))))
        "aé中😀")))
  (prop nil (fn () (eq (from-chars (Nil)) ""))))
