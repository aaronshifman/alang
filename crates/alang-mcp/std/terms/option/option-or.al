(namespace option)
(def option-or (fn (o p) (match o ((None) p) ((Some _) o))))
