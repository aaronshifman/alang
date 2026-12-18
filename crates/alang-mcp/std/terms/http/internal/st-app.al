(namespace http.internal)
(def st-app : (forall (e)
                (-> (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                  (! []
                    (-> ServerRequest
                      (! [div exn st | e] (ServerResponse [st | e]))))))
  (fn (app) (fn (req) (with-st (app req)))))
