(namespace http)
(spec route-patch : (forall (e)
                      (-> String
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        (! [exn] (Route e))))
  (prop examples
    (fn () (route-as (route-patch "/p/:x" (tag 299)) "PATCH" false))))
