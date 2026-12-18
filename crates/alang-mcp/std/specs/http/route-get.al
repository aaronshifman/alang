(namespace http)
(spec route-get : (forall (e)
                    (-> String
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [exn] (Route e))))
  (prop examples (fn () (route-as (route-get "/p/:x" (tag 299)) "GET" false))))
