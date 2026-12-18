(namespace net)
(def reader-line-max : (-> Int
                         Reader
                         (! [io st exn div] (Result Piece NetError)))
  (fn (m r)
    (if (< m 0)
      (Ok (NetTooLong))
      (read-cut r (fn (b i) (line-cut b m i)) bytes-length (room m 2) 0))))
