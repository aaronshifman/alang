(namespace http)
(def resp-status : (forall (e) (-> (ServerResponse e) (! [] Int)))
  (fn (r) (match r ((SrvResponse c _ _) c))))
