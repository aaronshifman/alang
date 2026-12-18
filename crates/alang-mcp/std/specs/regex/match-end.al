(namespace regex)
(spec match-end : (-> Match (! [] Int))
  (prop example
    (fn ()
      (match (regex-find (re "b+") "abbc")
        ((Some m) (eq (match-end m) 3))
        ((None) false)))))
