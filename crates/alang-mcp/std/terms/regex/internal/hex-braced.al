(namespace regex.internal)
(def hex-braced : (-> Int
                    (List (Pair Int Int))
                    Int
                    Int
                    (! [] (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (fn (at cs v k)
    (match cs
      ((Cons (Pair _ c) r)
        (if (eq c 125)
          (if (eq k 0)
            (err at "bad \\x{…}: 1 to 6 hex digits")
            (if (scalar? v)
              (Ok (Pair v r))
              (err at "bad \\x{…}: not a Unicode scalar value")))
          (let ((h (hexval c)))
            (if (if (>= h 0) (< k 6) false)
              (hex-braced at r (+ (* v 16) h) (+ k 1))
              (err at "bad \\x{…}: 1 to 6 hex digits")))))
      ((Nil) (err at "bad \\x{…}: missing }")))))
