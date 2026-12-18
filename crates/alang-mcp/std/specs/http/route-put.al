(namespace http)
(spec route-put : (forall (e)
                    (-> String
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [exn] (Route e))))
  (prop examples (fn () (route-as (route-put "/p/:x" (tag 299)) "PUT" false))))
