(namespace http.internal)
(law parser-agrees (fn (n reason hs body extra cuts lf) (match cuts ((Nil) (parser-examples parse-response)) (_ (parses-back parse-response n reason hs body extra cuts lf)))))
