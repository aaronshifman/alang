(namespace regex.internal)
(spec class-char : (-> Int (! [exn] String))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (class-char 97) "a")
          (Cons (eq (class-char 233) "é")
            (Cons (eq (class-char 32) " ")
              (Cons (eq (class-char 42) "\\x{00002a}")
                (Cons (eq (class-char 31) "\\x{00001f}") (Nil)))))))))
  (prop parses
    (fn (x)
      (let ((v (gen-scalar x)))
        (eq (parse (class-char v)) (Ok (Pair (lit false v) (Pair 0 (Nil)))))))))
