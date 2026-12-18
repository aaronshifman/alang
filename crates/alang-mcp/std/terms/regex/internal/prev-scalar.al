(namespace regex.internal)
(def prev-scalar : (-> String Int (! [exn] Int))
  (fn (s i)
    (if (<= i 0)
      -1
      (let ((b (string->bytes s)))
        (char->int (string-char-at (char-start b (- i 1)) s))))))
