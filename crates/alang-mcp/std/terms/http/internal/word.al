(namespace http.internal)
(def word
  (fn (s)
    (let ((t
            (from-chars
              (filter
                (fn (c) (if (>= (char->int c) 97) (<= (char->int c) 122) false))
                (chars s)))))
      (if (eq t "") "w" t))))
