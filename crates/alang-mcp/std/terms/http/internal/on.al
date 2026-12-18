(namespace http.internal)
(def on
  (fn (cl k s req)
    (match cl
      ((HttpClient _ _ mx _ _)
        (match (exchange s req mx)
          ((Ok (Pair r keep)) (let ((u (release cl k s keep))) (Ok r)))
          ((Err x) (let ((u (stream-close s))) (Err x))))))))
