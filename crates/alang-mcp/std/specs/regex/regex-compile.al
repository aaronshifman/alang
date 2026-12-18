(namespace regex)
(spec regex-compile : (-> String (! [exn] (Result Regex RegexError)))
  (prop errors-are-parse-errors
    (fn () (eq (regex-compile "a)") (Err (RegexError 1 "unmatched )")))))
  (prop fits
    (fn ()
      (match (regex-compile "a{1000}b{1000}(?:cd){1000}x{999}")
        ((Ok _) true)
        ((Err _) false))))
  (prop limit
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq (regex-compile "(?:a{1000}){10}")
            (Err
              (RegexError 0
                "pattern too large: 10003 states (the limit is 10000)")))
          (Cons
            (eq (regex-compile "a{1000}{1000}")
              (Err
                (RegexError 7
                  "bad repetition operator: a repetition of a repetition")))
            (Nil))))))
  (prop runs
    (fn ()
      (let ((go
              (fn (p s)
                (match (regex-compile p)
                  ((Ok re) (find-at re s 0 false))
                  ((Err _) (None))))))
        (list.all (fn (x) x)
          (Cons
            (eq (go "(a)|b" "xb")
              (Some (Cons 1 (Cons 2 (Cons -1 (Cons -1 (Nil)))))))
            (Cons
              (eq (go "x(a|b)*" "xab")
                (Some (Cons 0 (Cons 3 (Cons 2 (Cons 3 (Nil)))))))
              (Cons
                (eq (go "a{61}b|c" (string-append (repeat 60 "a") "c"))
                  (Some (Cons 60 (Cons 61 (Nil)))))
                (Cons (eq (go "^b" (string-append "a" (repeat 20 "b"))) (None))
                  (Nil)))))))))
  (prop source
    (fn ()
      (match (regex-compile "a(b|c)*")
        ((Ok re) (eq (regex-source re) "a(b|c)*"))
        ((Err _) false))))
  (prop too-large
    (fn ()
      (list.all
        (fn (p)
          (match (regex-compile p)
            ((Err (RegexError 0 why)) (starts-with "pattern too large" why))
            (_ false)))
        (Cons "(?:a{1000}){1000}"
          (Cons "((a{100}){100}){100}" (Cons "(?:a{1000}){11}" (Nil)))))))
  (prop total
    (fn (s)
      (match (regex-compile s)
        ((Ok re) (eq (regex-source re) s))
        ((Err (RegexError i _))
          (if (>= i 0) (<= i (string-length s)) false))))))
