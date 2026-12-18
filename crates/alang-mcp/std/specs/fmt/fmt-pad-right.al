(namespace fmt)
(spec fmt-pad-right : (-> Int String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (fmt-pad-right 4 "ab") "ab  ")
          (Cons (eq (fmt-pad-right 3 "é") "é  ")
            (Cons (eq (fmt-pad-right 1 "abc") "abc") (Nil)))))))
  (prop is-pad-right
    (fn (w s)
      (let ((k (% w 40))) (eq (fmt-pad-right k s) (pad-right k #\space s))))))
