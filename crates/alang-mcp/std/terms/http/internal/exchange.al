(namespace http.internal)
(def exchange (fn (c req mx) (match req ((HttpRequest m _ _ _) (match (tcp-write c (print-request req)) ((Err e) (Err (Pair (Net e) true))) ((Ok _) (receive c (response-parser m mx) false)))))))
