(namespace http.internal)
(def dial
  (fn (cl u)
    (match cl
      ((HttpClient ca _ _ _ _)
        (parts u
          (fn (s h p _ _)
            (match (tcp-connect h p)
              ((Err e) (Err (Net e)))
              ((Ok c)
                (match s
                  ((Https)
                    (match (tls-connect h ca c)
                      ((Ok t) (Ok (NetTls t)))
                      ((Err (TlsNet e)) (Err (Net e)))
                      ((Err e) (Err (Tls e)))))
                  ((Http) (Ok (NetPlain c))))))))))))
