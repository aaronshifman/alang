(namespace http)
(spec parse-request : (-> Bytes ReqParser (! [exn] ReqStep))
  (prop chunked
    (fn (n hs body cuts trailers lf)
      (chunked-requests-agree parse-request n hs body cuts trailers lf)))
  (prop continue
    (fn () (all (fn (x) x) (req-continue-examples parse-request true))))
  (prop eof (fn () (all (fn (x) x) (req-eof-examples parse-request true))))
  (prop framing
    (fn () (all (fn (x) x) (req-framing-examples parse-request true))))
  (prop generated
    (fn (n ps q hs body extra cuts)
      (requests-agree parse-request n ps q hs body extra cuts)))
  (prop headers
    (fn () (all (fn (x) x) (req-header-examples parse-request true))))
  (prop hosts (fn () (all (fn (x) x) (req-host-examples parse-request true))))
  (prop limits (fn () (all (fn (x) x) (req-limit-examples parse-request true))))
  (prop query (fn () (all (fn (x) x) (req-query-examples parse-request true))))
  (prop request-lines
    (fn () (all (fn (x) x) (req-line-examples parse-request true))))
  (prop waits (fn () (all (fn (x) x) (req-wait-examples parse-request)))))
