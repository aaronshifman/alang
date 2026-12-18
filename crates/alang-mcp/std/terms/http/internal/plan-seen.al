(namespace http.internal)
(def plan-seen
  (fn (p)
    (match p
      ((Plan head send keep)
        (Pair (unwrap-or "?" (bytes->string head))
          (Pair
            (match send
              ((SendNone) (Pair "none" #x""))
              ((SendBytes b) (Pair "bytes" b))
              ((SendChunked f)
                (Pair "chunked"
                  (first-pieces 1 (SrvResponse 200 (Nil) (BodyChunks f)))))
              ((SendRaw f)
                (Pair "raw"
                  (first-pieces 1 (SrvResponse 200 (Nil) (BodyChunks f))))))
            keep))))))
