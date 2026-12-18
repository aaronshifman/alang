(namespace http.internal)
(def decode
  (fn (b)
    (match (bytes->string b)
      ((Some s) s)
      ((None)
        (from-chars
          (map (fn (j) (int->char (bytes-get j b)))
            (range 0 (bytes-length b))))))))
