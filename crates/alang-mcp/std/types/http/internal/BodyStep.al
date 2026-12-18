(namespace http.internal)
(data BodyStep
  (BodyGo Bytes Frame (List (Pair Int Bytes)) Int)
  (BodyWait Frame)
  (BodyEnd Bytes Bytes)
  (BodyBad String)
  (BodyTooLarge))
