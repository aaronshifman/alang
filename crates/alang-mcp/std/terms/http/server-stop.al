(namespace http)
(def server-stop : (forall (e) (-> Int (Server e) (! [io exn async div] Bool)))
  (fn (grace srv)
    (match srv
      ((HttpServer _ _ l st _ done)
        (let ((u (listener-close l)))
          (match (with-mutex
                   (fn (cs)
                     (match cs
                       ((ConnState _ n xs t)
                         (Pair (ConnState true n (Nil) t) (Pair xs t)))))
                   st)
            ((Pair idle task)
              (let ((v
                      (fold (fn (w p) (match p ((Pair _ s) (stream-close s))))
                        unit
                        idle)))
                (match task
                  ((None) true)
                  ((Some t)
                    (match (timeout grace (fn () (recv done)))
                      ((Some _) true)
                      ((None)
                        (let ((x (cancel t)))
                          (let ((y (timeout grace (fn () (recv done)))))
                            false))))))))))))))
