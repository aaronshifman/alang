(namespace net)
(def reader-line-max (fn (r m) (if (< m 0) (Ok (NetTooLong)) (read-cut r (fn (b i) (line-cut b m i)) bytes-length (room (+ m 2)) 0))))
