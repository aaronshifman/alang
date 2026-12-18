(namespace http)
(spec route-head : (forall (e)
                     (-> String
                       (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                       (! [exn] (Route e))))
  (prop examples
    (fn () (route-as (route-head "/p/:x" (tag 299)) "HEAD" false))))
