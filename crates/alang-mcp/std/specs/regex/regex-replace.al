(namespace regex)
(spec regex-replace : (-> Regex String String (! [exn] String))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair p (Pair rep (Pair s want)))
                (eq (regex-replace (re p) rep s) want))))
          (Cons
            (Pair "(\\w+)@(\\w+)"
              (Pair "$2 at $1"
                (Pair "me@host, you@there" "host at me, there at you")))
            (Cons (Pair "(?<n>\\d)" (Pair "<${n}>" (Pair "a1b2" "a<1>b<2>")))
              (Cons (Pair "a" (Pair "$$" (Pair "banana" "b$n$n$")))
                (Cons (Pair "a" (Pair "${1}x$9$" (Pair "ba" "bx$")))
                  (Cons (Pair "x*" (Pair "-" (Pair "abc" "-a-b-c-")))
                    (Cons (Pair "a*" (Pair "-" (Pair "baac" "-b-c-")))
                      (Cons (Pair "é" (Pair "e" (Pair "café" "cafe")))
                        (Cons (Pair "é+" (Pair "[$0]" (Pair "éaéé" "[é]a[éé]")))
                          (Cons (Pair "b" (Pair "é" (Pair "abba" "aééa")))
                            (Cons
                              (Pair "(a)(b)?"
                                (Pair "$2$1" (Pair "ab a" "ba a")))
                              (Cons
                                (Pair "(a)" (Pair "$01${01}" (Pair "a" "aa")))
                                (Cons (Pair "x" (Pair "y" (Pair "" "")))
                                  (Nil)))))))))))))))))
  (prop identity (fn (s) (eq (regex-replace (re "b+|é") "$0" s) s)))
  (prop none
    (fn (s t)
      (let ((u (from-chars (filter (fn (c) (not (eq c #\x))) (chars s)))))
        (eq (regex-replace (re "x") t u) u)))))
