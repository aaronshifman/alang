(namespace regex.internal)
(def class-atom : (-> Int
                    Int
                    (List (Pair Int Int))
                    (! [exn]
                      (Result
                        (Pair (Pair (Option Int) (List (Pair Int Int)))
                          (List (Pair Int Int)))
                        RegexError)))
  (fn (at c r)
    (if (eq c 92)
      (match r
        ((Nil) (err at "trailing \\"))
        ((Cons (Pair _ e) r2)
          (match (class-escape e)
            ((Some (Pair neg rs))
              (Ok (Pair (Pair (None) (if neg (complement rs) rs)) r2)))
            ((None)
              (match (escaped-char at e r2)
                ((Err x) (Err x))
                ((Ok (Pair v r3))
                  (Ok (Pair (Pair (Some v) (Cons (Pair v v) (Nil))) r3))))))))
      (Ok (Pair (Pair (Some c) (Cons (Pair c c) (Nil))) r)))))
