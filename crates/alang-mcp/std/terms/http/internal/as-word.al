(namespace http.internal)
(def as-word
  (fn (s)
    (from-chars
      (map
        (fn (c)
          (if (is-alpha c)
            (if (< (char->int c) 128) c #\x)
            (if (is-digit c) c #\x)))
        (chars s)))))
