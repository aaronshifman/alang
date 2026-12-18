(namespace net)
(def serve : (forall (e)
               (-> (-> Conn (! e Unit))
                 Listener
                 (! [io exn async div | e] (Result Unit NetError))))
  (fn (handler l) (scope (fn (s) (accept-loop s l handler)))))
