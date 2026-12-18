(namespace http)
(spec route-post : (forall (e)
                     (-> String
                       (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                       (! [exn] (Route e))))
  (prop examples
    (fn () (route-as (route-post "/p/:x" (tag 299)) "POST" false))))
