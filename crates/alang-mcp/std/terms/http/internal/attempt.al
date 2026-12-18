(namespace http.internal)
(def attempt
  (fn (cl req)
    (match cl
      ((HttpClient _ _ _ _ m)
        (match req
          ((HttpRequest meth u _ _)
            (let ((k (origin u)))
              (match (with-mutex (fn (xs) (take-idle xs k)) m)
                ((None) (fresh cl k req))
                ((Some s)
                  (match (on cl k s req)
                    ((Ok r) (Ok r))
                    ((Err (Pair e stale))
                      (if (if stale
                            (if (eq meth "GET") true (eq meth "HEAD"))
                            false)
                        (fresh cl k req)
                        (Err e)))))))))))))
