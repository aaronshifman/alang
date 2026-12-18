(namespace http.internal)
(def respond-status : (forall (e)
                        (-> Int (ServerResponse e) (! [] (ServerResponse e))))
  (fn (c r) (match r ((SrvResponse _ hs b) (SrvResponse c hs b)))))
