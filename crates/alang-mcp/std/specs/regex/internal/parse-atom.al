(namespace regex.internal)
(spec parse-atom : (-> Int
                     Int
                     (List (Pair Int Int))
                     Int
                     (List (Pair String Int))
                     Bool
                     (! [exn div] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((ns (Cons (Pair "n" 1) (Nil))) (z (scalars "z")))
        (list.all (fn (b) b)
          (Cons
            (eq (parse-atom 2 40 (scalars "a)z") 3 ns true)
              (Ok
                (Pair (AGroup 4 (lit true 97))
                  (St (tail-of "a)z" 2) 4 ns true))))
            (Cons
              (eq (parse-atom 2 91 (scalars "a]z") 3 ns true)
                (Ok (Pair (lit true 97) (St (tail-of "a]z" 2) 3 ns true))))
              (Cons
                (eq (parse-atom 2 92 (scalars "x61z") 3 ns true)
                  (Ok (Pair (lit true 97) (St (tail-of "x61z" 3) 3 ns true))))
                (Cons
                  (eq (parse-atom 2 92 (scalars "qz") 3 ns true)
                    (Err (RegexError 2 "unknown escape \\q")))
                  (Cons
                    (eq (parse-atom 2 40 (scalars "a") 3 ns true)
                      (Err (RegexError 2 "missing )")))
                    (Cons
                      (eq (parse-atom 2 91 (scalars "a") 3 ns true)
                        (Err (RegexError 2 "missing ]")))
                      (Cons
                        (eq (parse-atom 2 46 z 3 ns true)
                          (Ok
                            (Pair (AClass true (Cons (Pair 10 10) (Nil)))
                              (St z 3 ns true))))
                        (Cons
                          (eq (parse-atom 2 94 z 3 ns true)
                            (Ok (Pair (AAssert 0) (St z 3 ns true))))
                          (Cons
                            (eq (parse-atom 2 36 z 3 ns true)
                              (Ok (Pair (AAssert 1) (St z 3 ns true))))
                            (Cons
                              (eq (parse-atom 2 107 z 3 ns true)
                                (Ok (Pair (lit true 107) (St z 3 ns true))))
                              (Cons
                                (eq (parse-atom 2 107 z 3 ns false)
                                  (Ok (Pair (lit false 107) (St z 3 ns false))))
                                (Nil)))))))))))))))))
