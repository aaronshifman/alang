(namespace regex.internal)
(spec escaped-char : (-> Int
                       Int
                       (List (Pair Int Int))
                       (! [exn]
                         (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (prop examples
    (fn ()
      (let ((r (scalars "z")))
        (list.all (fn (b) b)
          (Cons
            (eq
              (map (fn (c) (escaped-char 0 c r))
                (Cons 110
                  (Cons 116
                    (Cons 114
                      (Cons 102 (Cons 118 (Cons 46 (Cons 92 (Nil)))))))))
              (map (fn (v) (Ok (Pair v r)))
                (Cons 10
                  (Cons 9
                    (Cons 13 (Cons 12 (Cons 11 (Cons 46 (Cons 92 (Nil))))))))))
            (Cons
              (eq (escaped-char 4 120 (scalars "41z"))
                (Ok (Pair 65 (tail-of "41z" 2))))
              (Cons
                (eq (escaped-char 4 120 (Nil))
                  (Err (RegexError 4 "bad \\x escape: two hex digits or {…}")))
                (Cons
                  (eq (escaped-char 4 113 r)
                    (Err (RegexError 4 "unknown escape \\q")))
                  (Cons
                    (eq (escaped-char 4 49 r)
                      (Err (RegexError 4 "unknown escape \\1")))
                    (Cons
                      (eq (escaped-char 4 233 r)
                        (Err (RegexError 4 "unknown escape \\é")))
                      (Nil)))))))))))
  (prop punct
    (fn (c s)
      (let ((r (scalars s)))
        (match (nth (abs (% c 32)) (filter punct? (range 33 127)))
          ((Some k) (eq (escaped-char 0 k r) (Ok (Pair k r))))
          ((None) false))))))
