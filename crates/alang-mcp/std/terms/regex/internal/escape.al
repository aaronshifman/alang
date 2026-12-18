(namespace regex.internal)
(def escape : (-> Int
                (List (Pair Int Int))
                Bool
                (! [exn] (Result (Pair Ast (List (Pair Int Int))) RegexError)))
  (fn (at r ci)
    (match r
      ((Nil) (err at "trailing \\"))
      ((Cons (Pair _ c) r2)
        (match (class-escape c)
          ((Some (Pair neg rs)) (Ok (Pair (AClass neg rs) r2)))
          ((None)
            (if (eq c 98)
              (Ok (Pair (AAssert 2) r2))
              (match (escaped-char at c r2)
                ((Err e) (Err e))
                ((Ok (Pair v r3)) (Ok (Pair (lit ci v) r3)))))))))))
