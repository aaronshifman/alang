(namespace regex)
(spec regex-split : (-> Regex String (! [exn] (List String)))
  (prop count
    (fn (s)
      (let ((re (re "a")))
        (eq (length (regex-split re s)) (+ 1 (length (regex-find-all re s)))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c ((Pair p (Pair s want)) (eq (regex-split (re p) s) want))))
          (Cons
            (Pair ","
              (Pair "a,b,,c" (Cons "a" (Cons "b" (Cons "" (Cons "c" (Nil)))))))
            (Cons
              (Pair "\\s+"
                (Pair " a  b " (Cons "" (Cons "a" (Cons "b" (Cons "" (Nil)))))))
              (Cons
                (Pair ""
                  (Pair "ab" (Cons "" (Cons "a" (Cons "b" (Cons "" (Nil)))))))
                (Cons (Pair "x" (Pair "" (Cons "" (Nil))))
                  (Cons (Pair "é" (Pair "aéb" (Cons "a" (Cons "b" (Nil)))))
                    (Cons
                      (Pair "x*"
                        (Pair "éxé"
                          (Cons "" (Cons "é" (Cons "é" (Cons "" (Nil)))))))
                      (Nil)))))))))))
  (prop inverse
    (fn (s)
      (let ((re (re ",|;+| |é*")))
        (eq
          (interleave (regex-split re s) (map match-text (regex-find-all re s)))
          s)))))
