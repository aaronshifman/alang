(namespace http.internal)
(def respond-header : (forall (e)
                        (-> String
                          String
                          (ServerResponse e)
                          (! [exn] (ServerResponse e))))
  (fn (k v r)
    (if (token? k)
      (if (clean-value? v)
        (with-header k v r)
        (panic (string-append "set-header: a control byte in the value of " k)))
      (panic "set-header: the header name is not a token"))))
