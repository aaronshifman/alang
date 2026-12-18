(namespace http)
(def http-serve : (forall (e)
                    (-> ServerOpts
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      Listener
                      (! [io exn async] (Server e))))
  (fn (opts app l)
    (HttpServer opts
      app
      l
      (mutex (ConnState false 0 (Nil) (None)))
      (chan (max 1 (max-connections opts)))
      (chan 1))))
