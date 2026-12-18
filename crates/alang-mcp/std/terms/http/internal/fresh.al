(namespace http.internal)
(def fresh
  (fn (cl k req)
    (match req
      ((HttpRequest _ u _ _)
        (match (dial cl u)
          ((Err e) (Err e))
          ((Ok s)
            (match (on cl k s req)
              ((Ok r) (Ok r))
              ((Err (Pair e _)) (Err e)))))))))
