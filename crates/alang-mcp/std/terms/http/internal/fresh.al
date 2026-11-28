(namespace http.internal)
(def fresh (fn (cl k req) (match req ((HttpRequest _ (HttpUrl h p _ _) _ _) (match (tcp-connect h p) ((Err e) (Err (Net e))) ((Ok c) (match (on cl k c req) ((Ok r) (Ok r)) ((Err (Pair e _)) (Err e)))))))))
