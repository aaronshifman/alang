(namespace http)
(def json : (forall (e) (-> Int Json (! [exn] (ServerResponse e)))) (fn (code j) (match (json-print j) ((Ok t) (bytes code "application/json" (string->bytes t))) ((Err _) (text 500 "cannot encode JSON")))))
