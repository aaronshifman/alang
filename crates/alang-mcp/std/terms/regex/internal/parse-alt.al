(namespace regex.internal)
(def parse-alt : (-> St (! [exn div] (Result (Pair Ast St) RegexError))) (fn (st) (match (parse-cat st (Nil)) ((Err e) (Err e)) ((Ok (Pair xs st1)) (alt-rest st1 (Cons (cat xs) (Nil)))))))
