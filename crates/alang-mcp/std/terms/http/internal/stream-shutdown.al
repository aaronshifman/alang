(namespace http.internal)
(def stream-shutdown : (-> Stream (! [io exn] Bool))
  (fn (s)
    (match s
      ((NetPlain c) (match (tcp-shutdown c) ((Ok _) true) ((Err _) false)))
      ((NetTls _) false))))
