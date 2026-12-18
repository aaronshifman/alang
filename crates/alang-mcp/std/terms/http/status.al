(namespace http)
(def status : (forall (e) (-> Int (! [] (ServerResponse e))))
  (fn (code) (SrvResponse code (Nil) (BodyFull #x""))))
