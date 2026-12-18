(namespace json)
(spec json-parse : (-> String (! [exn] (Result Json JsonError)))
  (prop any-text (fn (s) (match (json-parse s) ((Ok _) true) ((Err _) true))))
  (prop control-strings
    (fn (cs)
      (let ((s
              (from-chars
                (map (fn (c) (int->char (bit-and (char->int c) 31))) cs))))
        (eq (json-parse (ok-text (json-print (JStr s)))) (Ok (JStr s))))))
  (prop deep-objects (fn () (object-depth-holds json-parse)))
  (prop depth (fn () (array-depth-holds json-parse)))
  (prop errors (fn () (parses-as json-parse (error-cases))))
  (prop nested-round-trip (fn (a b c) (round-trips json-parse 0 (nest a b c))))
  (prop numbers (fn () (parses-as json-parse (number-cases))))
  (prop prefixes
    (fn (k j)
      (match (json-print j)
        ((Ok t)
          (match (json-parse (from-chars (take (bit-and k 63) (chars t))))
            ((Ok _) true)
            ((Err _) true)))
        ((Err _) true))))
  (prop pretty-round-trip
    (fn (k j) (round-trips json-parse (+ 1 (bit-and k 7)) j)))
  (prop reparse
    (fn ()
      (all
        (fn (d)
          (match (json-parse d)
            ((Ok j) (eq (json-parse (ok-text (json-print j))) (Ok j)))
            ((Err _) false)))
        (corpus))))
  (prop round-trip (fn (j) (round-trips json-parse 0 j)))
  (prop strings
    (fn (s) (eq (json-parse (ok-text (json-print (JStr s)))) (Ok (JStr s)))))
  (prop strings-escapes (fn () (parses-as json-parse (string-cases))))
  (prop structure (fn () (parses-as json-parse (structure-cases))))
  (prop surrounded
    (fn (j)
      (match (json-print j)
        ((Ok t)
          (if (eq
                (json-parse
                  (string-append " \t\n\r" (string-append t "\r\n\t ")))
                (Ok j))
            (eq (json-parse (string-append t " x"))
              (Err (JsonError (+ 1 (string-length t)) "trailing characters")))
            false))
        ((Err _) true))))
  (prop u-escapes (fn (s) (eq (json-parse (u-escaped s)) (Ok (JStr s))))))
