(namespace http)
(spec parse-response : (-> Bytes HttpParser (! [exn] HttpStep))
  (prop chunked (fn () (all (fn (x) x) (parser-chunked parse-response true))))
  (prop framing (fn () (all (fn (x) x) (parser-framing parse-response true))))
  (prop generated
    (fn (n reason hs body extra cuts lf)
      (parses-back parse-response n reason hs body extra cuts lf)))
  (prop limits (fn () (all (fn (x) x) (parser-limits parse-response true))))
  (prop status-lines
    (fn () (all (fn (x) x) (parser-status parse-response true))))
  (prop waits (fn () (all (fn (x) x) (parser-waits parse-response true)))))
