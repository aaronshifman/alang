(namespace http.internal)
(def trim-ows
  (fn (s)
    (let ((strip
            (fn (cs)
              (fold
                (fn (acc c)
                  (match acc
                    ((Nil)
                      (if (eq c #\space)
                        acc
                        (if (eq c #\tab) acc (Cons c acc))))
                    ((Cons _ _) (Cons c acc))))
                (Nil)
                cs))))
      (from-chars (strip (strip (chars s)))))))
