(namespace regex.internal)
(def close-group : (-> Int
                     (Result (Pair Ast St) RegexError)
                     Bool
                     (-> Ast (! [] Ast))
                     (! [] (Result (Pair Ast St) RegexError)))
  (fn (at res ci wrap)
    (match res
      ((Err e) (Err e))
      ((Ok (Pair body st))
        (match st
          ((St cs g names _)
            (match cs
              ((Cons (Pair _ c) r)
                (if (eq c 41)
                  (Ok (Pair (wrap body) (St r g names ci)))
                  (err at "missing )")))
              ((Nil) (err at "missing )")))))))))
