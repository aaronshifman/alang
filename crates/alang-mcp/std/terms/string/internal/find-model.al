(namespace string.internal)
(def find-model (fn (s n) (find (fn (i) (starts-with (substring s i (string-length s)) n)) (offsets s))))
