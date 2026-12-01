(namespace http.internal)
(def segments : (-> String (! [exn] (List String))) (fn (s) (let ((t (if (starts-with "/" s) (substring 1 (string-length s) s) s))) (if (eq t "") (Nil) (split "/" t)))))
