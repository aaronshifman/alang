(namespace string.internal)
(def spaces-to-space
  (fn (s) (from-chars (map (fn (c) (if (is-space c) #\space c)) (chars s)))))
