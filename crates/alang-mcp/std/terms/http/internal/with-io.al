(namespace http.internal)
(def with-io : (forall (e)
                 (-> (ServerResponse e) (! [] (ServerResponse [io | e]))))
  (fn (r)
    (match r
      ((SrvResponse c hs body)
        (SrvResponse c
          hs
          (match body
            ((BodyFull b) (BodyFull b))
            ((BodyChunks f)
              (BodyChunks
                (the (-> Unit (! [div exn io | e] (Option Bytes)))
                  (fn () (f unit)))))))))))
