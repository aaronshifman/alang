(namespace http.internal)
(data (RespondStep e)
  (RespondEnd)
  (RespondPiece Bytes (-> Unit (! [div exn | e] (RespondStep e)))))
