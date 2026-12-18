(namespace regex.internal)
(spec name-go : (-> Int
                  (List (Pair Int Int))
                  (List Int)
                  (! [exn]
                    (Result (Pair String (List (Pair Int Int))) RegexError)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (name-go 0 (scalars "_a9>z") (Nil))
            (Ok (Pair "_a9" (tail-of "_a9>z" 4))))
          (Cons
            (eq (name-go 0 (scalars "c>z") (Cons 98 (Cons 97 (Nil))))
              (Ok (Pair "abc" (tail-of "c>z" 2))))
            (Cons (eq (name-go 0 (scalars "ab>") (Nil)) (Ok (Pair "ab" (Nil))))
              (Cons
                (eq (name-go 0 (tail-of "(?<>" 3) (Nil))
                  (Err (RegexError 3 "empty group name")))
                (Cons
                  (eq (name-go 0 (tail-of "(?<9a>" 3) (Nil))
                    (Err
                      (RegexError 3 "a group name starts with a letter or _")))
                  (Cons
                    (eq (name-go 0 (tail-of "(?<a-b>" 3) (Nil))
                      (Err
                        (RegexError 4
                          "a group name holds letters, digits and _ only")))
                    (Cons
                      (eq (name-go 0 (tail-of "(?<ab" 3) (Nil))
                        (Err (RegexError 0 "missing > after the group name")))
                      (Nil))))))))))))
