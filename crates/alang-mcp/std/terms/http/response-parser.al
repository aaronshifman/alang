(namespace http)
(def response-parser : (-> String Int (! [] HttpParser))
  (fn (method mx)
    (HttpParser (eq method "HEAD") (max 0 mx) 65536 #x"" (Head 0 0 (Nil) 0))))
