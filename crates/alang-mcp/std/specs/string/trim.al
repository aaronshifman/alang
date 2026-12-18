(namespace string)
(spec trim : (-> String (! [exn] String))
  (prop ends
    (fn (xs)
      (match (chars (trim (spaced xs)))
        ((Nil) true)
        ((Cons c r)
          (if (is-space c)
            false
            (match (reverse r)
              ((Nil) true)
              ((Cons d _) (not (is-space d)))))))))
  (prop examples
    (fn ()
      (if (eq (trim " \t a b \r\n") "a b")
        (if (eq (trim (spaces)) "") (eq (trim "é") "é") false)
        false)))
  (prop idempotent
    (fn (xs) (let ((s (spaced xs))) (eq (trim (trim s)) (trim s)))))
  (prop padded
    (fn (s)
      (eq (trim (string-append (spaces) (string-append s (spaces)))) (trim s))))
  (prop solid
    (fn (c s d)
      (let ((t
              (string-append (char->string (solid c))
                (string-append s (char->string (solid d))))))
        (eq (trim t) t)))))
