(namespace http)
(def http-test-raw : (forall (e) (-> Bytes (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [st div exn async | e] Bytes))) (fn (input app) (let ((out (ref #x""))) (let ((u (serve-conn server-defaults (ref-io out) (the (-> ServerRequest (! [div exn st | e] (ServerResponse [st | e]))) (fn (r) (with-st (app r)))) input))) (ref-get out)))))
