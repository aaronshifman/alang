(namespace http.internal)
(def recover-with : (forall (e)
                      (-> (-> String (! [div exn | e] Unit))
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        (! []
                          (-> ServerRequest
                            (! [div exn | e] (ServerResponse e))))))
  (fn (log h)
    (fn (req)
      (match (catch-fault (fn () (h req)))
        ((Ok r) r)
        ((Err (Pair c m))
          (let ((u (log (fault-line (req-method req) (req-path req) c m))))
            (text 500 "Internal Server Error")))))))
