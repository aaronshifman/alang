(namespace http.internal)
(spec head-done? : (-> ReqParser (! [] Bool))
  (prop examples
    (fn ()
      (let ((at
              (fn (s)
                (match (parse-request (string->bytes s) (request-parser 999 99))
                  ((ReqNeedMore p) (Some (head-done? p)))
                  ((ReqContinue p) (Some (head-done? p)))
                  (_ (None))))))
        (all (fn (x) (match x ((Pair s want) (eq (at s) want))))
          (Cons (Pair "GET / HTTP/1.1\r\nHo" (Some false))
            (Cons (Pair "\r\n" (Some false))
              (Cons
                (Pair "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\na"
                  (Some true))
                (Cons
                  (Pair
                    "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n"
                    (Some true))
                  (Cons
                    (Pair
                      "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n1\r\n"
                      (Some true))
                    (Nil)))))))))))
