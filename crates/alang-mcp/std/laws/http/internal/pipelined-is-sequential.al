(namespace http.internal)
(law pipelined-is-sequential
  (fn (w v)
    (let ((a (word w)) (b (word v)))
      (eq (http-test-raw (two-requests a b) echo)
        (bytes-append
          (http-test
            (make-request "GET"
              (string-append "/" a)
              (Cons (Pair "Host" "h") (Nil))
              #x"")
            echo)
          (http-test
            (make-request "GET"
              (string-append "/" b)
              (Cons (Pair "Host" "h") (Nil))
              #x"")
            echo))))))
