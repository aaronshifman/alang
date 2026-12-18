(namespace string.internal)
(def offsets
  (fn (s)
    (reverse
      (fold
        (fn (acc c)
          (match acc
            ((Cons i _) (Cons (+ i (string-length (char->string c))) acc))
            ((Nil) acc)))
        (Cons 0 (Nil))
        (chars s)))))
