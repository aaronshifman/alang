(namespace http.internal)
(def write-plan : (forall (e) (-> (Io e) (Plan e) (! [div exn | e] Bool))) (fn (io p) (match io ((Io _ write _ _) (match p ((Plan head send keep) (if (write head) (if (send-body io send) keep false) false)))))))
