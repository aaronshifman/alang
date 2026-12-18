(namespace http.internal)
(def serve-conn : (forall (e)
                    (-> ServerOpts
                      (Io e)
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      Bytes
                      (! [div exn async | e] Unit)))
  (fn (opts io app buf)
    (match io
      ((Io read _ mark _ linger)
        (if (mark true)
          unit
          (let ((p (request-parser (max-head opts) (max-body opts))))
            (match (if (eq (bytes-length buf) 0) (read true) (Got buf))
              ((Got b)
                (match (request-loop opts
                         (now-ms unit)
                         io
                         app
                         false
                         (parse-request b p))
                  ((Some rest) (serve-conn opts io app rest))
                  ((None) (linger unit))))
              (_ unit))))))))
