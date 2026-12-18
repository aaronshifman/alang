(namespace regex.internal)
(def parse : (-> String
               (! [exn]
                 (Result (Pair Ast (Pair Int (List (Pair String Int))))
                   RegexError)))
  (fn (src)
    (match (parse-alt (St (scalars src) 0 (Nil) false))
      ((Err e) (Err e))
      ((Ok (Pair ast st))
        (match st
          ((St cs g names _)
            (match cs
              ((Cons (Pair at _) _) (err at "unmatched )"))
              ((Nil) (Ok (Pair ast (Pair g (reverse names))))))))))))
