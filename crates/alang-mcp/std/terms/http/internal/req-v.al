(namespace http.internal)
(def req-v
  (fn (m minor hs)
    (SrvRequest m
      "/"
      ""
      (Nil)
      (Cons (Pair "Host" "h") hs)
      #x""
      (Pair "" 0)
      minor
      (Nil))))
