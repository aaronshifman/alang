(namespace http.internal)
(def keep? : (forall (e)
               (-> Bool ServerRequest (ServerResponse e) (! [exn] Bool)))
  (fn (stopping req resp)
    (if stopping
      false
      (if (connection-has (req-headers req) "close")
        false
        (if (connection-has (resp-headers resp) "close")
          false
          (if (eq (req-version req) 1)
            true
            (connection-has (req-headers req) "keep-alive")))))))
