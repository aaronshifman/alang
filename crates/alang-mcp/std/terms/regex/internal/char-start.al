(namespace regex.internal)
(def char-start : (-> Bytes Int (! [exn div] Int))
  (fn (b j)
    (if (<= j 0)
      0
      (if (eq (shift-right-logical 6 (bytes-get j b)) 2)
        (char-start b (- j 1))
        j))))
