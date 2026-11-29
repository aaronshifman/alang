(namespace string.internal)
(def find-model (fn (s n) (find (fn (i) (starts-with (substring i (string-length s) s) n)) (offsets s))))
