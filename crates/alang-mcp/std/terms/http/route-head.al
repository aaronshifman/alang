(namespace http)
(def route-head : (forall (e)
                    (-> String
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [exn] (Route e))))
  (fn (pattern h) (route "HEAD" pattern h)))
