(namespace http)
(def wrap : (forall (e1 e2 e3)
              (->
                (-> (-> ServerRequest (! [div exn | e2] (ServerResponse e2)))
                  (! []
                    (-> ServerRequest (! [div exn | e3] (ServerResponse e3)))))
                (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1)))
                  (! []
                    (-> ServerRequest (! [div exn | e2] (ServerResponse e2)))))
                (! []
                  (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1)))
                    (! []
                      (-> ServerRequest
                        (! [div exn | e3] (ServerResponse e3))))))))
  (fn (outer inner) (fn (h) (outer (inner h)))))
