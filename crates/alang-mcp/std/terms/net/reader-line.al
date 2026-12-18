(namespace net)
(def reader-line : (-> Reader
                     (! [io st exn div] (Result (Option Bytes) NetError)))
  (fn (r)
    (option-of
      (read-cut r
        (fn (b i) (line-cut b (bytes-length b) i))
        bytes-length
        (fn (b) 65536)
        0))))
