(namespace json)
(law parse-round-trips
  (fn (k a b c s)
    (if (round-trips json-parse (bit-and k 3) (nest a b c))
      (eq (json-parse (ok-text (json-print (JStr s)))) (Ok (JStr s)))
      false)))
