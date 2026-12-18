(namespace http.internal)
(law requests-parse-back
  (fn (n ps q hs body extra cuts)
    (requests-agree parse-request n ps q hs body extra cuts)))
