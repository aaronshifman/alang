(namespace http)
(spec resp-headers : (forall (e)
                       (-> (ServerResponse e)
                         (! [] (List (Pair String String)))))
  (prop field
    (fn (c hs b) (eq (resp-headers (SrvResponse c hs (BodyFull b))) hs))))
