(namespace bytes.internal)
(def ascii-lower : (-> String (! [exn] String))
  (fn (s)
    (from-chars
      (map
        (fn (c)
          (let ((k (char->int c)))
            (if (if (<= 65 k) (<= k 70) false) (int->char (+ k 32)) c)))
        (chars s)))))
