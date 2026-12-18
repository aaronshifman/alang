(namespace regex.internal)
(spec bracket : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (bracket false (Cons (Pair 97 99) (Cons (Pair 120 120) (Nil))))
            "[a-cx]")
          (Cons (eq (bracket true (Cons (Pair 45 45) (Nil))) "[^\\x{00002d}]")
            (Cons (eq (bracket true (Cons (Pair 48 57) (Nil))) "[^0-9]")
              (Nil))))))))
