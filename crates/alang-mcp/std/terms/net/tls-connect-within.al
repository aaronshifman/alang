(namespace net)
(def tls-connect-within : (-> Int
                            (Option Bytes)
                            String
                            Int
                            (! [io exn async]
                              (Option (Result Stream TlsError))))
  (fn (ms extra-ca host port)
    (timeout ms
      (fn ()
        (match (tcp-connect host port)
          ((Err e) (Err (TlsNet e)))
          ((Ok c)
            (match (tls-connect host extra-ca c)
              ((Err e) (Err e))
              ((Ok t) (Ok (NetTls t))))))))))
