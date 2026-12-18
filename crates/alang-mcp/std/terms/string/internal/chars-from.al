(namespace string.internal)
(def chars-from
  (fn (s i)
    (if (>= i (string-length s))
      (Nil)
      (let ((c (string-char-at i s)))
        (Cons c (chars-from s (+ i (string-length (char->string c)))))))))
