(namespace regex.internal)
(def parse-cat : (-> St
                   (List Ast)
                   (! [exn div] (Result (Pair (List Ast) St) RegexError)))
  (fn (st acc)
    (match st
      ((St cs g names ci)
        (match cs
          ((Nil) (Ok (Pair (reverse acc) st)))
          ((Cons (Pair at c) r)
            (if (if (eq c 124) true (eq c 41))
              (Ok (Pair (reverse acc) st))
              (if (flag-i? cs)
                (parse-cat (St (drop 4 cs) g names true) acc)
                (if (if (eq c 42)
                      true
                      (if (eq c 43)
                        true
                        (if (eq c 63)
                          true
                          (if (eq c 123) (is-some (counts r)) false))))
                  (err at "missing argument to repetition operator")
                  (match (parse-atom at c r g names ci)
                    ((Err e) (Err e))
                    ((Ok (Pair a st2))
                      (match (parse-repeat a st2)
                        ((Err e) (Err e))
                        ((Ok (Pair a2 st3))
                          (parse-cat st3 (Cons a2 acc)))))))))))))))
