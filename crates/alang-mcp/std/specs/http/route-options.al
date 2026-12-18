(namespace http)
(spec route-options : (forall (e)
                        (-> String
                          (-> ServerRequest
                            (! [div exn | e] (ServerResponse e)))
                          (! [exn] (Route e))))
  (prop examples
    (fn () (route-as (route-options "/p/:x" (tag 299)) "OPTIONS" false))))
