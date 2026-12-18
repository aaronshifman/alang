(namespace http)
(def timeout-each : (forall (e)
                      (-> Int
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        (! []
                          (-> ServerRequest
                            (! [div exn async | e]
                              (ServerResponse [async | e]))))))
  (fn (ms h)
    (fn (req)
      (match (within ms (fn () (h req)))
        ((Some r) (with-async r))
        ((None) (text 504 "Gateway Timeout"))))))
