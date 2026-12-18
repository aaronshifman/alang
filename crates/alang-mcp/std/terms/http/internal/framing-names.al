(namespace http.internal)
(def framing-names
  (Cons "content-length" (Cons "transfer-encoding" (Cons "connection" (Nil)))))
