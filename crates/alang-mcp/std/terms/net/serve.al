(namespace net)
(def serve : (forall (e) (-> Listener (-> Conn (! e Unit)) (! [io exn async div | e] (Result Unit NetError)))) (fn (l handler) (scope (fn (s) (accept-loop s l handler)))))
