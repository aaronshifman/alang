(namespace http)
(def route : (forall (e)
               (-> String
                 String
                 (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                 (! [exn] (Route e))))
  (fn (method pattern h) (HttpRoute method (internal.pattern pattern) h)))
