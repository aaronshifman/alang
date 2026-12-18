(namespace http.internal)
(def sock-io : (forall (e)
                 (-> ServerOpts
                   (Mutex ConnState)
                   Int
                   Stream
                   (! [async] (Io [io async | e]))))
  (fn (opts st id s)
    (let ((first (mutex 0)))
      (let ((stamp
              (the (-> Unit (! [div exn io async | e] Unit))
                (fn ()
                  (let ((now (now-ms unit)))
                    (with-mutex (fn (t) (Pair now unit)) first))))))
        (let ((mark
                (the (-> Bool (! [div exn io async | e] Bool))
                  (fn (idle)
                    (let ((u (if idle (stamp unit) unit)))
                      (with-mutex
                        (fn (cs)
                          (match cs
                            ((ConnState stop _ _ _)
                              (Pair (set-idle id s idle cs) stop))))
                        st))))))
          (Io
            (the (-> Bool (! [div exn io async | e] Read))
              (fn (idle)
                (let ((ms
                        (if idle
                          (idle-timeout opts)
                          (- (request-timeout opts)
                            (- (now-ms unit)
                              (with-mutex (fn (t) (Pair t t)) first))))))
                  (match (timeout ms (fn () (stream-read 65536 s)))
                    ((Some (Ok b))
                      (if (eq (bytes-length b) 0)
                        (Eof)
                        (let ((u (if idle (stamp unit) unit))) (Got b))))
                    ((Some (Err _)) (Eof))
                    ((None) (TimedOut))))))
            (the (-> Bytes (! [div exn io async | e] Bool))
              (fn (b) (match (stream-write b s) ((Ok _) true) ((Err _) false))))
            mark
            (the (-> String (! [div exn io async | e] Unit))
              (fn (line) (eprintln line)))
            (the (-> Unit (! [div exn io async | e] Unit))
              (fn ()
                (if (stream-shutdown s)
                  (if (mark false)
                    unit
                    (drain s (+ (now-ms unit) linger-ms) linger-bytes))
                  unit)))))))))
