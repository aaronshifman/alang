(namespace http.internal)
(def answer : (forall (e)
                (-> ServerOpts
                  Int
                  (Io e)
                  (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                  ServerRequest
                  (! [div exn async | e] Bool)))
  (fn (opts t0 io app req)
    (match io
      ((Io _ _ mark log _)
        (let ((left (- (request-timeout opts) (- (now-ms unit) t0))))
          (match (match (within left (fn () ((recover-with log app) req)))
                   ((Some r) (Pair (mark false) r))
                   ((None) (Pair true (error-response 408 "request timeout"))))
            ((Pair closing resp)
              (let ((u
                      (match (bad-response resp)
                        ((Some why)
                          (log
                            (fault-line (req-method req)
                              (req-path req)
                              "http.bad_response"
                              why)))
                        ((None) unit))))
                (write-plan io req (plan closing req resp))))))))))
