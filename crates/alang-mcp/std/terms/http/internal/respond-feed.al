(namespace http.internal)
(def respond-feed : (forall (e)
                      (-> Bytes
                        (-> Unit (! [div exn st | e] (RespondStep [st | e])))
                        (! [st] (-> Unit (! [div exn st | e] (Option Bytes))))))
  (fn (b next)
    (let ((rest
            (ref
              (the (-> Unit (! [div exn st | e] (RespondStep [st | e])))
                (fn () (RespondPiece b next))))))
      (fn ()
        (let ((f (ref-get rest))
              (u
                (ref-set!
                  (fn ()
                    (panic "http-handler: the body faulted on an earlier call"))
                  rest)))
          (match (f unit)
            ((RespondEnd)
              (let ((u (ref-set! (fn () (RespondEnd)) rest))) (None)))
            ((RespondPiece x more)
              (let ((u (ref-set! more rest))) (Some x)))))))))
