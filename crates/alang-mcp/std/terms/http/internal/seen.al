(namespace http.internal)
(def seen
  (fn (h req)
    (match (h req)
      ((SrvResponse s hs b)
        (Pair s (Pair hs (body-bytes (SrvResponse s hs b))))))))
