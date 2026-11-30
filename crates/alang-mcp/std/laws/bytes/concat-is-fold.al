(namespace bytes)
(law concat-is-fold (fn (bs) (eq (bytes-concat bs) (concat-model bs))))
