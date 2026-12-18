(namespace http)
(def route-options : (forall (e)
                       (-> String
                         (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                         (! [exn] (Route e))))
  (fn (pattern h) (route "OPTIONS" pattern h)))
