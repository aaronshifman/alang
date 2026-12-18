(namespace http.internal)
(def with-async : (forall (e)
                    (-> (ServerResponse e) (! [] (ServerResponse [async | e]))))
  (fn (r)
    (match r
      ((SrvResponse c hs body)
        (SrvResponse c
          hs
          (match body
            ((BodyFull b) (BodyFull b))
            ((BodyChunks f)
              (BodyChunks
                (the (-> Unit (! [div exn async | e] (Option Bytes)))
                  (fn () (f unit)))))))))))
