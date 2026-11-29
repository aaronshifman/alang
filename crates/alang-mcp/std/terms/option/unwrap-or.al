(namespace option)
(def unwrap-or (fn (d o) (match o ((None) d) ((Some x) x))))
