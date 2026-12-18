(namespace http)
(data ServerRequest
  (SrvRequest String
    String
    String
    (List (Pair String String))
    (List (Pair String String))
    Bytes
    (Pair String Int)
    Int
    (List (Pair String String))))
