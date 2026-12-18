(namespace regex)
(spec match-text : (-> Match (! [exn] String))
  (prop example
    (fn ()
      (match (regex-find (re "é+") "aééb")
        ((Some m) (eq (match-text m) "éé"))
        ((None) false)))))
