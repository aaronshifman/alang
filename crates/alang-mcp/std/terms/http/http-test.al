(namespace http)
(def http-test : (forall (e)
                   (-> ServerRequest
                     (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                     (! [st div exn async | e] Bytes)))
  (fn (req app)
    (let ((out (ref #x"")))
      (let ((u
              (answer server-defaults
                (now-ms unit)
                (ref-io out)
                (st-app app)
                req)))
        (ref-get out)))))
