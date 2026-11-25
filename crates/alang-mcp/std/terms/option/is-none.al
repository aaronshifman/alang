(namespace option)
(def is-none (fn (o) (match o ((None) true) ((Some _) false))))
