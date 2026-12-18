(namespace http)
(def route-get : (forall (e)
                   (-> String
                     (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                     (! [exn] (Route e))))
  (fn (pattern h) (route "GET" pattern h)))
