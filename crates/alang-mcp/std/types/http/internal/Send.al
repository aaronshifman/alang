(namespace http.internal)
(data (Send e) (SendNone) (SendBytes Bytes) (SendChunked (-> Unit (! [div exn | e] (Option Bytes)))) (SendRaw (-> Unit (! [div exn | e] (Option Bytes)))))
