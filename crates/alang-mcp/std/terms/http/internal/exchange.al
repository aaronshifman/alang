(namespace http.internal)
(def exchange (fn (c req mx) (match req ((HttpRequest m _ hs _) (match (tcp-write (print-request req) c) ((Err e) (Err (Pair (Net e) true))) ((Ok _) (match (receive c (response-parser m mx) #x"") ((Ok (Pair r keep)) (Ok (Pair r (if keep (not (connection-has hs "close")) false)))) ((Err x) (Err x)))))))))
