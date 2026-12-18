(namespace http)
(data HttpStep
  (HttpNeedMore HttpParser)
  (HttpDone Response Bytes)
  (HttpBad String)
  (HttpTooLarge))
