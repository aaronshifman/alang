(namespace http)
(def route-put : (forall (e)
                   (-> String
                     (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                     (! [exn] (Route e))))
  (fn (pattern h) (route "PUT" pattern h)))
