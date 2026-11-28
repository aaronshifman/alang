(namespace http.internal)
(def check-request (fn (r) (match r ((HttpRequest m _ hs _) (if (token? m) (check-headers hs) (Some "the method is not a token"))))))
