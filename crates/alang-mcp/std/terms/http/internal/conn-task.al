(namespace http.internal)
(def conn-task : (forall (e)
                   (-> ServerOpts
                     (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                     (Mutex ConnState)
                     (Chan Unit)
                     Int
                     Conn
                     (! [io exn async div | e] Unit)))
  (fn (opts app st slots id c)
    (let ((s (NetPlain c)))
      (let ((r
              (catch-fault
                (the (-> Unit (! [io exn async div | e] Unit))
                  (fn ()
                    (let ((peer
                            (match (conn-addrs c) ((Pair _ remote) remote))))
                      (serve-conn opts
                        (the (Io [io async | e]) (sock-io opts st id s))
                        (fn (req)
                          (with-io (with-async (app (with-peer peer req)))))
                        #x"")))))))
        (let ((u
                (match r
                  ((Ok _) unit)
                  ((Err (Pair code m))
                    (log-quietly
                      (string-append "connection fault: "
                        (string-append code
                          (string-append ": " (escape-controls m)))))))))
          (let ((v
                  (catch-fault
                    (fn ()
                      (with-mutex (fn (cs) (Pair (set-idle id s false cs) unit))
                        st))))
                (w (stream-close s)))
            (match (catch-fault (fn () (recv slots))) (_ unit))))))))
