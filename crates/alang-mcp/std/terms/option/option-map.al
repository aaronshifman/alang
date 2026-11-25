(namespace option)
(def option-map (fn (f o) (match o ((None) (None)) ((Some x) (Some (f x))))))
