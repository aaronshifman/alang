(namespace net)
(def reader-until-max (fn (r d m) (if (eq (bytes-length d) 0) (Ok (NetEof)) (if (< m 0) (Ok (NetTooLong)) (read-cut r (fn (b i) (until-cut b d m i)) (resume d) (room (+ m (bytes-length d))) 0)))))
