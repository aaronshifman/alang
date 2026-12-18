(namespace regex.internal)
(def hex-escape : (-> Int
                    (List (Pair Int Int))
                    (! [] (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (fn (at r)
    (match r
      ((Cons (Pair _ c) r2)
        (if (eq c 123)
          (hex-braced at r2 0 0)
          (match r2
            ((Cons (Pair _ d) r3)
              (let ((h1 (hexval c)) (h2 (hexval d)))
                (if (if (>= h1 0) (>= h2 0) false)
                  (Ok (Pair (+ (* h1 16) h2) r3))
                  (err at "bad \\x escape: two hex digits or {…}"))))
            ((Nil) (err at "bad \\x escape: two hex digits or {…}")))))
      ((Nil) (err at "bad \\x escape: two hex digits or {…}")))))
