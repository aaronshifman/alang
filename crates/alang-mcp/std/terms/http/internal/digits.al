(namespace http.internal)
(def digits
  (fn (base n up)
    (let ((ds
            (if (eq base 10)
              "0123456789"
              (if up "0123456789ABCDEF" "0123456789abcdef"))))
      (let ((go (fn (k) (string-char-at (below k base) ds))))
        (from-chars
          (Cons (go n)
            (Cons (go (/ n base)) (Cons (go (/ n (* base base))) (Nil)))))))))
