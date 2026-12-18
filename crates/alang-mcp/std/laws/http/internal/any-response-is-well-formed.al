(namespace http.internal)
(law any-response-is-well-formed
  (fn (n k v)
    (match (client-reads "GET"
             (http-test (make-request "GET" "/" (Nil) #x"")
               (fn (req)
                 (SrvResponse n (Cons (Pair k v) (Nil)) (BodyFull #x"61")))))
      ((Some _) true)
      ((None) false))))
