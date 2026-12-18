(namespace http.internal)
(law continue-comes-first
  (fn (b)
    (let ((n (from-int (bytes-length b))))
      (let ((head
              (string-append
                "POST /e HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: "
                (string-append n "\r\n\r\n"))))
        (if (eq (bytes-length b) 0)
          true
          (if (eq
                (run-conn (Cons (Got (string->bytes head)) (Cons (Got b) (Nil)))
                  body-length)
                (Pair
                  (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n")
                    (expect-text 200 n false))
                  (Nil)))
            (eq
              (run-conn (Cons (Got (bytes-append (string->bytes head) b)) (Nil))
                body-length)
              (Pair (expect-text 200 n false) (Nil)))
            false))))))
