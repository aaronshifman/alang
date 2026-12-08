(namespace regex)
(spec match-named : (-> String Match (! [exn] (Option String))) (prop example (fn () (match (regex-find (re "(?<k>\\w+)=(?<v>\\w*)") "x a=1") ((Some m) (if (eq (match-named "k" m) (Some "a")) (eq (match-named "v" m) (Some "1")) false)) ((None) false)))))
