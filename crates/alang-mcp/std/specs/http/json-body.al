(namespace http)
(spec json-body : (-> ServerRequest (! [exn] (Result Json JsonError)))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair b r) (eq (json-body (post-of b)) r))))
        (Cons (Pair #x"ff" (Err (JsonError 0 "body is not UTF-8")))
          (Cons
            (Pair (string->bytes "x")
              (Err (JsonError 0 "unexpected character")))
            (Cons
              (Pair (string->bytes " [1, \"é\"] ")
                (Ok (JArr (Cons (JInt 1) (Cons (JStr "é") (Nil))))))
              (Cons (Pair #x"" (json-parse ""))
                (Cons (Pair (string->bytes "{\"a\":") (json-parse "{\"a\":"))
                  (Cons
                    (Pair #x"5b31ff5d" (Err (JsonError 0 "body is not UTF-8")))
                    (Nil))))))))))
  (prop round-trips
    (fn (j)
      (match (json-print j)
        ((Ok t) (eq (json-body (post-of (string->bytes t))) (Ok j)))
        ((Err _) (json-500 (json 200 j)))))))
