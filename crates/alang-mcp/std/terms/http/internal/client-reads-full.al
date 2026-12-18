(namespace http.internal)
(def client-reads-full
  (fn (method out)
    (let ((done
            (fn (s)
              (match s
                ((HttpDone r rest)
                  (if (eq (bytes-length rest) 0) (Some r) (None)))
                (_ (None))))))
      (match (parse-response out (response-parser method 1000000))
        ((HttpNeedMore q) (done (parse-response #x"" q)))
        (s (done s))))))
