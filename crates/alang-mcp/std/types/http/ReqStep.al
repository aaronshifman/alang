(namespace http)
(data ReqStep
  (ReqNeedMore ReqParser)
  (ReqContinue ReqParser)
  (ReqDone ServerRequest Bytes)
  (ReqBad Int String)
  (ReqEof))
