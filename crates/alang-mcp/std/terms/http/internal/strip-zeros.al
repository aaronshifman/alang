(namespace http.internal)
(def strip-zeros
  (fn (cs)
    (match cs
      ((Cons c r) (if (eq c #\0) (strip-zeros r) (from-chars cs)))
      ((Nil) ""))))
