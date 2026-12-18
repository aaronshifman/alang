(namespace http)
(def limit-body : (forall (e)
                    (-> Int
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! []
                        (-> ServerRequest
                          (! [div exn | e] (ServerResponse e))))))
  (fn (n h)
    (fn (req)
      (if (> (bytes-length (req-body req)) (max 0 n))
        (text 413 "Content Too Large")
        (h req)))))
