(namespace http.internal)
(law http-1-0-closes
  (fn ()
    (eq
      (http-test-raw
        (string->bytes "GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.0\r\n\r\n")
        echo)
      (expect-text 200 "/a" true))))
