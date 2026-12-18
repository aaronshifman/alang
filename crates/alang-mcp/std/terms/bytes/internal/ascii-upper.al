(namespace bytes.internal)
(def ascii-upper : (-> String (! [exn] String))
  (fn (s)
    (from-chars
      (map
        (fn (c)
          (let ((k (char->int c)))
            (if (if (<= 97 k) (<= k 102) false) (int->char (- k 32)) c)))
        (chars s)))))
