(namespace net)
(def reader-exact (fn (r n) (if (< n 0) (Ok (None)) (internal.take r (fn (b) (take-exact b n))))))
