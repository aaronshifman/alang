(namespace http)
(def http-handler : (forall (e)
                      (-> (-> ServerRequest (! [Respond div exn st | e] Unit))
                        (! []
                          (-> ServerRequest
                            (! [div exn st | e] (ServerResponse [st | e]))))))
  (fn (body)
    (fn (req)
      (let ((head (ref (the (ServerResponse [st | e]) (status 200))))
            (sent (ref false)))
        (match (handle (let ((u (body req))) (RespondEnd))
                 (set-status (c k)
                   (if (ref-get sent)
                     (panic
                       "set-status: after the first write (the head has gone out)")
                     (let ((u
                             (ref-set! (respond-status c (ref-get head)) head)))
                       (k unit))))
                 (set-header (n v k)
                   (if (ref-get sent)
                     (panic
                       "set-header: after the first write (the head has gone out)")
                     (let ((u
                             (ref-set! (respond-header n v (ref-get head))
                               head)))
                       (k unit))))
                 (write (b k)
                   (let ((u (ref-set! true sent)))
                     (RespondPiece b (fn () (k unit)))))
                 (finish (k) (RespondEnd)))
          ((RespondEnd) (ref-get head))
          ((RespondPiece b next)
            (respond-body (BodyChunks (respond-feed b next))
              (ref-get head))))))))
