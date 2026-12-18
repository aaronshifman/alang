(namespace set.internal)
(def valid
  (fn (s)
    (let ((xs (set-to-list s)))
      (if (ascending xs) (eq (set-size s) (length xs)) false))))
