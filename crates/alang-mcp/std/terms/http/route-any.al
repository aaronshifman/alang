(namespace http)
(def route-any : (forall (e)
                   (-> String
                     (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                     (! [exn] (Route e))))
  (fn (pattern h) (route "*" pattern h)))
