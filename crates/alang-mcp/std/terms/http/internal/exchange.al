(namespace http.internal)
(def exchange
  (fn (s req mx)
    (match req
      ((HttpRequest m _ hs _)
        (match (stream-write (print-request req) s)
          ((Err e) (Err (Pair (Net e) true)))
          ((Ok _)
            (match (receive s (response-parser m mx) #x"")
              ((Ok (Pair r keep))
                (Ok (Pair r (if keep (not (connection-has hs "close")) false))))
              ((Err x) (Err x)))))))))
