(namespace http)
(def server-run : (forall (e)
                    (-> (Server e)
                      (! [io exn async div | e] (Result Unit NetError))))
  (fn (srv)
    (match srv
      ((HttpServer opts app l st slots done)
        (let ((r
                (catch-fault
                  (the
                    (-> Unit (! [io exn async div | e] (Result Unit NetError)))
                    (fn ()
                      (scope
                        (fn (sc)
                          (let ((t
                                  (spawn
                                    (the
                                      (-> Unit
                                        (! [io exn async div | e]
                                          (Result Unit NetError)))
                                      (fn ()
                                        (scope
                                          (fn (inner)
                                            (accept-loop inner
                                              opts
                                              app
                                              l
                                              st
                                              slots
                                              0
                                              (None))))))
                                    sc)))
                            (let ((u
                                    (with-mutex
                                      (fn (cs)
                                        (match cs
                                          ((ConnState stop n xs _)
                                            (Pair (ConnState stop n xs (Some t))
                                              unit))))
                                      st)))
                              (await t))))))))))
          (let ((u (close done)))
            (match r
              ((Ok x) x)
              ((Err (Pair code m))
                (if (eq code "task.cancelled")
                  (Ok unit)
                  (panic (string-append code (string-append ": " m))))))))))))
