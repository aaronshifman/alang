(namespace http.internal)
(def accept-loop : (forall (e)
                     (-> Scope
                       ServerOpts
                       (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                       Listener
                       (Mutex ConnState)
                       (Chan Unit)
                       Int
                       (Option String)
                       (! [io exn async div | e] (Result Unit NetError))))
  (fn (sc opts app l st slots pause last)
    (let ((u (send unit slots))
          (again
            (the (-> String (! [io exn async div | e] (Result Unit NetError)))
              (fn (why)
                (let ((v
                        (if (eq (Some why) last)
                          unit
                          (log-quietly
                            (string-append "accept: " (escape-controls why)))))
                      (next (backoff pause)))
                  (let ((w (recv slots)) (x (sleep next)))
                    (accept-loop sc opts app l st slots next (Some why))))))))
      (match (catch-fault (fn () (tcp-accept l)))
        ((Ok (Err (Closed))) (Ok unit))
        ((Ok (Err e)) (again (show e)))
        ((Err (Pair code m))
          (again (string-append code (string-append ": " m))))
        ((Ok (Ok c))
          (let ((id
                  (with-mutex
                    (fn (cs)
                      (match cs
                        ((ConnState stop n xs t)
                          (Pair (ConnState stop (+ n 1) xs t) n))))
                    st)))
            (let ((t
                    (spawn
                      (the (-> Unit (! [io exn async div | e] Unit))
                        (fn () (conn-task opts app st slots id c)))
                      sc)))
              (accept-loop sc opts app l st slots 0 (None)))))))))
