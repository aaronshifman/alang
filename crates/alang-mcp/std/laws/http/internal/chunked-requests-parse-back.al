(namespace http.internal)
(law chunked-requests-parse-back
  (fn (n hs body cuts trailers lf)
    (chunked-requests-agree parse-request n hs body cuts trailers lf)))
