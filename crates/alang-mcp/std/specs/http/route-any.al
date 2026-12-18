(namespace http)
(spec route-any : (forall (e)
                    (-> String
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [exn] (Route e))))
  (prop examples
    (fn ()
      (all (fn (m) (route-as (route-any "/p/:x" (tag 299)) m true))
        (Cons "GET" (Cons "BREW" (Nil)))))))
