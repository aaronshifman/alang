(namespace http)
(def route-patch : (forall (e)
                     (-> String
                       (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                       (! [exn] (Route e))))
  (fn (pattern h) (route "PATCH" pattern h)))
