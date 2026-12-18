(namespace regex.internal)
(spec class-atom : (-> Int
                     Int
                     (List (Pair Int Int))
                     (! [exn]
                       (Result
                         (Pair (Pair (Option Int) (List (Pair Int Int)))
                           (List (Pair Int Int)))
                         RegexError)))
  (prop examples
    (fn ()
      (let ((z (scalars "z")))
        (list.all (fn (b) b)
          (Cons
            (eq (class-atom 1 97 z)
              (Ok (Pair (Pair (Some 97) (Cons (Pair 97 97) (Nil))) z)))
            (Cons
              (eq (class-atom 1 92 (scalars "dz"))
                (Ok (Pair (Pair (None) digit-ranges) (tail-of "dz" 1))))
              (Cons
                (eq (class-atom 1 92 (scalars "Dz"))
                  (Ok
                    (Pair (Pair (None) (complement digit-ranges))
                      (tail-of "Dz" 1))))
                (Cons
                  (eq (class-atom 1 92 (scalars "nz"))
                    (Ok
                      (Pair (Pair (Some 10) (Cons (Pair 10 10) (Nil)))
                        (tail-of "nz" 1))))
                  (Cons
                    (eq (class-atom 1 92 (scalars "]z"))
                      (Ok
                        (Pair (Pair (Some 93) (Cons (Pair 93 93) (Nil)))
                          (tail-of "]z" 1))))
                    (Cons
                      (eq (class-atom 1 92 (scalars "x41z"))
                        (Ok
                          (Pair (Pair (Some 65) (Cons (Pair 65 65) (Nil)))
                            (tail-of "x41z" 3))))
                      (Cons
                        (eq (class-atom 1 92 (Nil))
                          (Err (RegexError 1 "trailing \\")))
                        (Cons
                          (eq (class-atom 1 92 (scalars "q"))
                            (Err (RegexError 1 "unknown escape \\q")))
                          (Nil))))))))))))))
