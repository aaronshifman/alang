(namespace regex)
(spec regex-source : (-> Regex (! [] String))
  (prop example
    (fn ()
      (match (regex-compile "x+")
        ((Ok re) (eq (regex-source re) "x+"))
        ((Err _) false)))))
