(namespace http)
(def route-delete : (forall (e)
                      (-> String
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        (! [exn] (Route e))))
  (fn (pattern h) (route "DELETE" pattern h)))
