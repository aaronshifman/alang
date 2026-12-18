(namespace string)
(spec trim-start : (-> String (! [exn] String))
  (prop example (fn () (eq (trim-start " \ta b ") "a b ")))
  (prop keeps-the-end
    (fn (s)
      (if (eq (trim s) "")
        true
        (eq (trim-start (string-append s (spaces)))
          (string-append (trim-start s) (spaces))))))
  (prop no-leading-space
    (fn (s)
      (match (chars (trim-start s))
        ((Nil) true)
        ((Cons c _) (not (is-space c))))))
  (prop suffix (fn (s) (ends-with (trim-start s) s)))
  (prop with-end-is-trim (fn (s) (eq (trim-start (trim-end s)) (trim s)))))
