(namespace http.internal)
(law http-1-0-closes (fn () (eq (run-mem (string->bytes "GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.0\r\n\r\n") echo) (expect-text 200 "/a" true))))
