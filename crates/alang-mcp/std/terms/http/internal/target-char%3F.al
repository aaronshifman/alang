(namespace http.internal)
(def target-char?
  (fn (c) (let ((k (char->int c))) (if (<= k 32) false (not (eq k 127))))))
