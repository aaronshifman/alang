(namespace regex)
(spec regex-find-all : (-> Regex String (! [exn] (List Match)))
  (prop disjoint
    (fn (s)
      (let ((ms (regex-find-all (re "a|b*") s)))
        (ascending
          (concat
            (map (fn (m) (Cons (match-start m) (Cons (match-end m) (Nil))))
              ms))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair p (Pair s want))
                (eq (map match-text (regex-find-all (re p) s)) want))))
          (Cons
            (Pair "\\d+"
              (Pair "a1b22c333" (Cons "1" (Cons "22" (Cons "333" (Nil))))))
            (Cons
              (Pair "a*" (Pair "baac" (Cons "" (Cons "aa" (Cons "" (Nil))))))
              (Cons (Pair "" (Pair "é" (Cons "" (Cons "" (Nil)))))
                (Cons (Pair "é" (Pair "aéé" (Cons "é" (Cons "é" (Nil)))))
                  (Cons (Pair "x" (Pair "abc" (Nil)))
                    (Cons (Pair "\\ba" (Pair "a" (Cons "a" (Nil))))
                      (Cons
                        (Pair "\\b\\w"
                          (Pair "ab cé d"
                            (Cons "a" (Cons "c" (Cons "d" (Nil))))))
                        (Nil))))))))))))
  (prop first
    (fn (s)
      (let ((re (re "a|é+")))
        (eq
          (span
            (match (regex-find-all re s) ((Cons m _) (Some m)) ((Nil) (None))))
          (span (regex-find re s))))))
  (prop groups
    (fn ()
      (eq (map (fn (m) (match-group 1 m)) (regex-find-all (re "(a)|b") "ab"))
        (Cons (Some "a") (Cons (None) (Nil))))))
  (prop spans
    (fn ()
      (eq
        (map (fn (m) (Pair (match-start m) (match-end m)))
          (regex-find-all (re "b*") "abbé"))
        (Cons (Pair 0 0) (Cons (Pair 1 3) (Cons (Pair 5 5) (Nil))))))))
