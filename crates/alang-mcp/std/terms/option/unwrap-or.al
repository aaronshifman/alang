(namespace option)
(def unwrap-or (fn (o d) (match o ((None) d) ((Some x) x))))
