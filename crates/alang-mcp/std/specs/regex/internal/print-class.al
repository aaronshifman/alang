(namespace regex.internal)
(spec print-class : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (print-class false (Cons (Pair 97 97) (Nil))) "a")
          (Cons (eq (print-class true (Cons (Pair 97 97) (Nil))) "[^a]")
            (Cons (eq (print-class false (Cons (Pair 97 98) (Nil))) "[a-b]")
              (Cons (eq (print-class true (Cons (Pair 10 10) (Nil))) ".")
                (Cons
                  (eq (print-class false (Cons (Pair 10 10) (Nil)))
                    "\\x{00000a}")
                  (Cons
                    (eq (print-class true (Cons (Pair 10 11) (Nil)))
                      "[^\\x{00000a}-\\x{00000b}]")
                    (Cons
                      (eq (print-class true (Cons (Pair 9 10) (Nil)))
                        "[^\\x{000009}-\\x{00000a}]")
                      (Cons
                        (eq
                          (print-class false
                            (Cons (Pair 97 97) (Cons (Pair 99 99) (Nil))))
                          "[ac]")
                        (Nil)))))))))))))
