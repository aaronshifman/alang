(namespace regex.internal)
(def parse-class : (-> Int
                     (List (Pair Int Int))
                     Int
                     (List (Pair String Int))
                     Bool
                     (! [exn] (Result (Pair Ast St) RegexError)))
  (fn (at r g names ci)
    (let ((neg (next-is? 94 r)))
      (match (class-items at (if neg (drop 1 r) r) (Nil) true)
        ((Err e) (Err e))
        ((Ok (Pair rs r2))
          (Ok
            (Pair (AClass neg (if ci (fold-case rs) (normalize rs)))
              (St r2 g names ci))))))))
