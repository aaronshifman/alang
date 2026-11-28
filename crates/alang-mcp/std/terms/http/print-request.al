(namespace http)
(def print-request (fn (r) (match r ((HttpRequest _ _ _ body) (bytes-append (string->bytes (string-append (join (request-lines r) "\r\n") "\r\n\r\n")) body)))))
