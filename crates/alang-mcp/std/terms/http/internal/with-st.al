(namespace http.internal)
(def with-st : (forall (e)
                 (-> (ServerResponse e) (! [] (ServerResponse [st | e]))))
  (fn (r)
    (match r
      ((SrvResponse c hs body)
        (SrvResponse c
          hs
          (match body
            ((BodyFull b) (BodyFull b))
            ((BodyChunks f)
              (BodyChunks
                (the (-> Unit (! [div exn st | e] (Option Bytes)))
                  (fn () (f unit)))))))))))
