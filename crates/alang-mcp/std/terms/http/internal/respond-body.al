(namespace http.internal)
(def respond-body : (forall (e) (-> (Body e) (ServerResponse e) (! [] (ServerResponse e)))) (fn (b r) (match r ((SrvResponse c hs _) (SrvResponse c hs b)))))
