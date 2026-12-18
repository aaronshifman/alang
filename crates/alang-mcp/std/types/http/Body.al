(namespace http)
(data (Body e)
  (BodyFull Bytes)
  (BodyChunks (-> Unit (! [div exn | e] (Option Bytes)))))
