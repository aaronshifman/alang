(namespace http)
(def make-request : (-> String
                      String
                      (List (Pair String String))
                      Bytes
                      (! [exn] ServerRequest))
  (fn (method target headers body)
    (match (request-target method target)
      ((Err _)
        (panic (string-append "make-request: bad request target: " target)))
      ((Ok (Pair auth (Pair path q)))
        (SrvRequest method
          path
          q
          (query-pairs q)
          (match auth ((None) headers) ((Some a) (with-authority a headers)))
          body
          (Pair "127.0.0.1" 0)
          1
          (Nil))))))
