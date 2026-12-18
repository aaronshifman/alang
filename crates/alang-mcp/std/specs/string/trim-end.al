(namespace string)
(spec trim-end : (-> String (! [exn] String))
  (prop example (fn () (eq (trim-end " a b \n") " a b")))
  (prop keeps-the-start
    (fn (s)
      (if (eq (trim s) "")
        true
        (eq (trim-end (string-append (spaces) s))
          (string-append (spaces) (trim-end s))))))
  (prop no-trailing-space
    (fn (s)
      (match (reverse (chars (trim-end s)))
        ((Nil) true)
        ((Cons c _) (not (is-space c))))))
  (prop prefix (fn (s) (starts-with (trim-end s) s)))
  (prop with-start-is-trim (fn (s) (eq (trim-end (trim-start s)) (trim s)))))
