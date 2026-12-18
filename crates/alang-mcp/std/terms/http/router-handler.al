(namespace http)
(def router-handler : (forall (e)
                        (-> (Router e)
                          (! []
                            (-> ServerRequest
                              (! [div exn | e] (ServerResponse e))))))
  (fn (r)
    (fn (req)
      (match (select (req-method req) (req-path req) r)
        ((Chose i ps)
          (match r
            ((HttpRouter rs)
              (match (nth i rs)
                ((Some (HttpRoute _ _ h))
                  (h
                    (match req
                      ((SrvRequest m p q qs hs b peer v _)
                        (SrvRequest m p q qs hs b peer v ps)))))
                ((None) not-found)))))
        ((Wrong ms)
          (with-header "Allow" (join ", " ms) (text 405 "Method Not Allowed")))
        ((NoRoute) not-found)))))
