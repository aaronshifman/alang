(namespace http.internal)
(def as-seg
  (fn (s)
    (let ((t
            (from-chars
              (map
                (fn (c)
                  (let ((k (char->int c)))
                    (if (<= k 32)
                      #\x
                      (if (eq k 127)
                        #\x
                        (if (is-some (string-find (char->string c) "/?#:.[]@"))
                          #\x
                          c)))))
                (chars s)))))
      (if (eq t "") "x" t))))
