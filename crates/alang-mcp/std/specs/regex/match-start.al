(namespace regex)
(spec match-start : (-> Match (! [] Int))
  (prop example
    (fn ()
      (match (regex-find (re "b+") "abbc")
        ((Some m) (eq (match-start m) 1))
        ((None) false)))))
