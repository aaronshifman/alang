(namespace option)
(def option-bind (fn (f o) (match o ((None) (None)) ((Some x) (f x)))))
