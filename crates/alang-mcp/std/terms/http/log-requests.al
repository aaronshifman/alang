(namespace http)
(def log-requests : (forall (e)
                      (->
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        (! []
                          (-> ServerRequest
                            (! [div exn io async | e]
                              (ServerResponse [io async | e]))))))
  (fn (h)
    (fn (req)
      (let ((t0 (now-ms)))
        (let ((r (h req)))
          (let ((u
                  (eprintln
                    (log-line (req-method req)
                      (req-path req)
                      (resp-status r)
                      (- (now-ms) t0)))))
            (with-io (with-async r))))))))
