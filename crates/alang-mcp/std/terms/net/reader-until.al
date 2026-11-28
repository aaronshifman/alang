(namespace net)
(def reader-until (fn (r d) (if (eq (bytes-length d) 0) (Ok (None)) (option-of (read-cut r (fn (b i) (until-cut b d (bytes-length b) i)) (resume d) (fn (b) 65536) 0)))))
