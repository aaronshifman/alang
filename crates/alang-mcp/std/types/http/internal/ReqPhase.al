(namespace http.internal)
(data ReqPhase
  (ReqHead Int Int (List Bytes))
  (ReqBody ServerRequest Frame (List (Pair Int Bytes)) Int))
