(namespace net.internal)
(def accept-loop : (forall (e)
                     (-> Scope
                       Listener
                       (-> Conn (! e Unit))
                       (! [io exn async div | e] (Result Unit NetError))))
  (fn (s l handler)
    (match (tcp-accept l)
      ((Err (Closed)) (Ok unit))
      ((Err e) (Err e))
      ((Ok c)
        (let ((t
                (spawn
                  (the (-> Unit (! [io | e] Unit))
                    (fn () (let ((u (handler c))) (tcp-close c))))
                  s)))
          (accept-loop s l handler))))))
