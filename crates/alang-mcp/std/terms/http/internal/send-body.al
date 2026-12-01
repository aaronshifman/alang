(namespace http.internal)
(def send-body : (forall (e) (-> (Io e) (Send e) (! [div exn | e] Bool))) (fn (io send) (match io ((Io _ write _ _) (match send ((SendNone) true) ((SendBytes b) (write b)) ((SendChunked _) false) ((SendRaw _) false))))))
