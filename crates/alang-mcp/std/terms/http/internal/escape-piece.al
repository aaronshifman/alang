(namespace http.internal)
(def escape-piece
  (fn (plus n)
    (let ((k (below n 5)) (b (below (/ n 5) 128)))
      (if (eq k 0)
        (let ((d (digits 16 b (eq (below (/ n 640) 2) 0))))
          (Pair
            (from-chars
              (Cons #\%
                (Cons (string-char-at 1 d) (Cons (string-char-at 0 d) (Nil)))))
            (char->string (int->char b))))
        (if (eq k 1)
          (Pair "+" (if plus " " "+"))
          (if (eq k 2)
            (Pair "%g" "%g")
            (if (eq k 3)
              (let ((c (char->string (int->char (+ 97 (below b 26))))))
                (Pair c c))
              (Pair "é" "é"))))))))
