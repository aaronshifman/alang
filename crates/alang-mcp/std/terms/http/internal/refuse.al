(namespace http.internal)
(def refuse : (forall (e) (-> (Io e) Int String (! [div exn | e] Unit)))
  (fn (io c why)
    (let ((u
            (write-plan io
              no-request
              (plan true no-request (error-response c why)))))
      unit)))
