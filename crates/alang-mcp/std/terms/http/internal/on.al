(namespace http.internal)
(def on (fn (cl k c req) (match cl ((HttpClient _ mx _ _) (match (exchange c req mx) ((Ok (Pair r keep)) (let ((u (release cl k c keep))) (Ok r))) ((Err x) (let ((u (tcp-close c))) (Err x))))))))
