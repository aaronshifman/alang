(namespace net)
(def reader-until (fn (r d) (if (eq (bytes-length d) 0) (Ok (None)) (internal.take r (fn (b) (split-until b d))))))
