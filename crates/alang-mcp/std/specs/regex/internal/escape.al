(namespace regex.internal)
(spec escape : (-> Int
                 (List (Pair Int Int))
                 Bool
                 (! [exn] (Result (Pair Ast (List (Pair Int Int))) RegexError)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (escape 2 (Nil) false) (Err (RegexError 2 "trailing \\")))
          (Cons
            (eq (escape 2 (scalars "dz") false)
              (Ok (Pair (AClass false digit-ranges) (tail-of "dz" 1))))
            (Cons
              (eq (escape 2 (scalars "Wz") true)
                (Ok (Pair (AClass true word-ranges) (tail-of "Wz" 1))))
              (Cons
                (eq (escape 2 (scalars "bz") false)
                  (Ok (Pair (AAssert 2) (tail-of "bz" 1))))
                (Cons
                  (eq (escape 2 (scalars "Dz") false)
                    (Ok (Pair (AClass true digit-ranges) (tail-of "Dz" 1))))
                  (Cons
                    (eq (escape 2 (scalars "x41z") true)
                      (Ok (Pair (lit true 65) (tail-of "x41z" 3))))
                    (Cons
                      (eq (escape 2 (scalars "x41z") false)
                        (Ok (Pair (lit false 65) (tail-of "x41z" 3))))
                      (Cons
                        (eq (escape 2 (scalars ".z") false)
                          (Ok (Pair (lit false 46) (tail-of ".z" 1))))
                        (Cons
                          (eq (escape 2 (scalars "q") false)
                            (Err (RegexError 2 "unknown escape \\q")))
                          (Nil))))))))))))))
