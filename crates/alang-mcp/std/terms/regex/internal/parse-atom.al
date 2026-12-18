(namespace regex.internal)
(def parse-atom : (-> Int
                    Int
                    (List (Pair Int Int))
                    Int
                    (List (Pair String Int))
                    Bool
                    (! [exn div] (Result (Pair Ast St) RegexError)))
  (fn (at c r g names ci)
    (if (eq c 40)
      (parse-group at r g names ci)
      (if (eq c 91)
        (parse-class at r g names ci)
        (if (eq c 92)
          (match (escape at r ci)
            ((Err e) (Err e))
            ((Ok (Pair a r2)) (Ok (Pair a (St r2 g names ci)))))
          (if (eq c 46)
            (Ok
              (Pair (AClass true (Cons (Pair 10 10) (Nil))) (St r g names ci)))
            (if (eq c 94)
              (Ok (Pair (AAssert 0) (St r g names ci)))
              (if (eq c 36)
                (Ok (Pair (AAssert 1) (St r g names ci)))
                (Ok (Pair (lit ci c) (St r g names ci)))))))))))
