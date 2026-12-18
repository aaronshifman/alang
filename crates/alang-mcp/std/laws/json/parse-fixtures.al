(namespace json)
(law parse-fixtures
  (fn ()
    (if (parses-as json-parse
          (append (number-cases)
            (append (string-cases) (append (structure-cases) (error-cases)))))
      (all
        (fn (d)
          (match (json-parse d)
            ((Ok j) (round-trips json-parse 0 j))
            ((Err _) false)))
        (corpus))
      false)))
