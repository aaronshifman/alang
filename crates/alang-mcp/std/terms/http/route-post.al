(namespace http)
(def route-post : (forall (e)
                    (-> String
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [exn] (Route e))))
  (fn (pattern h) (route "POST" pattern h)))
