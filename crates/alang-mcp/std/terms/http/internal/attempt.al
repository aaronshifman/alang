(namespace http.internal)
(def attempt (fn (cl req) (match cl ((HttpClient _ _ _ m) (match req ((HttpRequest meth u _ _) (let ((k (key u))) (match (with-mutex m (fn (xs) (take-idle xs k))) ((None) (fresh cl k req)) ((Some c) (match (on cl k c req) ((Ok r) (Ok r)) ((Err (Pair e stale)) (if (if stale (if (eq meth "GET") true (eq meth "HEAD")) false) (fresh cl k req) (Err e)))))))))))))
