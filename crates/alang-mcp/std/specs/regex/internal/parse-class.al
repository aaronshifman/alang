(namespace regex.internal)
(spec parse-class : (-> Int
                      (List (Pair Int Int))
                      Int
                      (List (Pair String Int))
                      Bool
                      (! [exn] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((ns (Cons (Pair "n" 1) (Nil))))
        (list.all (fn (b) b)
          (Cons
            (eq (parse-class 0 (scalars "c-ea]z") 3 ns false)
              (Ok
                (Pair
                  (AClass false (Cons (Pair 97 97) (Cons (Pair 99 101) (Nil))))
                  (St (tail-of "c-ea]z" 5) 3 ns false))))
            (Cons
              (eq (parse-class 0 (scalars "^k]z") 3 ns true)
                (Ok
                  (Pair
                    (AClass true
                      (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
                    (St (tail-of "^k]z" 3) 3 ns true))))
              (Cons
                (eq (parse-class 0 (scalars "^]]") 0 (Nil) false)
                  (Ok
                    (Pair (AClass true (Cons (Pair 93 93) (Nil)))
                      (St (Nil) 0 (Nil) false))))
                (Cons
                  (eq (parse-class 0 (scalars "ba]") 0 (Nil) false)
                    (Ok
                      (Pair (AClass false (Cons (Pair 97 98) (Nil)))
                        (St (Nil) 0 (Nil) false))))
                  (Cons
                    (eq (parse-class 0 (scalars "^k]") 0 (Nil) false)
                      (Ok
                        (Pair (AClass true (Cons (Pair 107 107) (Nil)))
                          (St (Nil) 0 (Nil) false))))
                    (Cons
                      (eq (parse-class 0 (scalars "ba]") 0 (Nil) true)
                        (Ok
                          (Pair
                            (AClass false
                              (Cons (Pair 65 66) (Cons (Pair 97 98) (Nil))))
                            (St (Nil) 0 (Nil) true))))
                      (Cons
                        (eq (parse-class 4 (scalars "^") 0 (Nil) false)
                          (Err (RegexError 4 "missing ]")))
                        (Nil)))))))))))))
