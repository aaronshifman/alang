(namespace regex.internal)
(def alt-rest : (-> St
                  (List Ast)
                  (! [exn div] (Result (Pair Ast St) RegexError)))
  (fn (st acc)
    (match st
      ((St cs g names ci)
        (if (next-is? 124 cs)
          (match (parse-cat (St (drop 1 cs) g names ci) (Nil))
            ((Err e) (Err e))
            ((Ok (Pair xs st2)) (alt-rest st2 (Cons (cat xs) acc))))
          (Ok
            (Pair (match acc ((Cons x (Nil)) x) (_ (AAlt (reverse acc))))
              st)))))))
