(namespace http)
(spec resp-status : (forall (e) (-> (ServerResponse e) (! [] Int)))
  (prop field
    (fn (c hs b) (eq (resp-status (SrvResponse c hs (BodyFull b))) c))))
