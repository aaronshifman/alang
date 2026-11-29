(namespace http)
(def print-request (fn (r) (match r ((HttpRequest _ _ _ body) (bytes-append (string->bytes (string-append (join "\r\n" (request-lines r)) "\r\n\r\n")) body)))))
