(namespace http.internal)
(law bad-requests-close-without-the-handler
  (fn ()
    (eq
      (http-test-raw
        (string->bytes
          "GET / HTTP/1.1\r\n\r\nGET /x HTTP/1.1\r\nHost: h\r\n\r\n")
        (tag 299))
      (expect-error 400 "missing or repeated host"))))
