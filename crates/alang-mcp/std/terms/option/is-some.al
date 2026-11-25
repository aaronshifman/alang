(namespace option)
(def is-some (fn (o) (match o ((None) false) ((Some _) true))))
