(namespace http.internal)
(law parser-agrees
  (fn (n reason hs body extra cuts lf)
    (parses-back parse-response n reason hs body extra cuts lf)))
