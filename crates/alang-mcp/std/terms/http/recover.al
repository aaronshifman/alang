(namespace http)
(def recover : (forall (e)
                 (-> (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                   (! []
                     (-> ServerRequest
                       (! [div exn io | e] (ServerResponse [io | e]))))))
  (fn (h)
    (recover-with
      (the (-> String (! [div exn io | e] Unit)) (fn (line) (eprintln line)))
      (fn (req) (with-io (h req))))))
