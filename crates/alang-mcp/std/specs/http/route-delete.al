(namespace http)
(spec route-delete : (forall (e)
                       (-> String
                         (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                         (! [exn] (Route e))))
  (prop examples
    (fn () (route-as (route-delete "/p/:x" (tag 299)) "DELETE" false))))
