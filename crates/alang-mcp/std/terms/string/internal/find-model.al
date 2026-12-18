(namespace string.internal)
(def find-model
  (fn (s n)
    (find (fn (i) (starts-with n (substring i (string-length s) s)))
      (offsets s))))
