(namespace http.internal)
(def respond-plain
  (fn (c hs xs)
    (fn (req)
      (fold (fn (r p) (match p ((Pair k v) (with-header k v r))))
        (SrvResponse c
          (Nil)
          (match xs ((Nil) (BodyFull #x"")) (_ (BodyChunks (pieces xs)))))
        hs))))
